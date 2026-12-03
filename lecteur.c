/*
 * Lecteur A/V - C natif Win32 + libmpv (chargée dynamiquement)
 * Compilation : voir build.sh  (mingw-w64, x86_64)
 */
#define UNICODE
#define _UNICODE
#define WIN32_LEAN_AND_MEAN
#define WINVER 0x0A00
#define _WIN32_WINNT 0x0A00
#include <winsock2.h>
#include <windows.h>
#include <bcrypt.h>
#include <windowsx.h>
#include <commdlg.h>
#include <shellapi.h>
#include <commctrl.h>
#include <urlmon.h>
#include <wininet.h>
#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <ctype.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#define COBJMACROS
#include <objbase.h>
#include <mmdeviceapi.h>
#include <audioclient.h>
#include <shlobj.h>
#include <shlwapi.h>
#include <wincrypt.h>
#include <winnetwk.h>

#define MYFILE L"mes_chaines.m3u"

/* ---------- API libmpv minimale ---------- */
typedef struct mpv_handle mpv_handle;
typedef struct { int event_id; int error; uint64_t reply_userdata; void *data; } mpv_event;
typedef struct { int num_args; const char **args; } mpv_event_client_message;
enum { MPV_FMT_STRING = 1, MPV_FMT_FLAG = 3, MPV_FMT_DOUBLE = 5 };
enum { EV_SHUTDOWN = 1, EV_FILE_LOADED = 8, EV_CLIENT_MSG = 16 };

static mpv_handle *(*p_create)(void);
static int (*p_initialize)(mpv_handle *);
static int (*p_set_option_string)(mpv_handle *, const char *, const char *);
static int (*p_command)(mpv_handle *, const char **);
static int (*p_get_property)(mpv_handle *, const char *, int, void *);
static char *(*p_get_property_string)(mpv_handle *, const char *);
static int (*p_set_property_string)(mpv_handle *, const char *, const char *);
static mpv_event *(*p_wait_event)(mpv_handle *, double);
static void (*p_free)(void *);
static void (*p_terminate_destroy)(mpv_handle *);

/* ---------- état ---------- */
static HMODULE gDll; static wchar_t gDllPath[MAX_PATH];
#define WM_LAV_LOADED (WM_APP + 1)
#define WM_LAV_FS     (WM_APP + 2)
#define WM_LAV_ESC    (WM_APP + 3)
#define WM_LAV_TRACKS (WM_APP + 4)
#define WM_LAV_OPEN   (WM_APP + 5)
#define WM_LAV_NEWVER (WM_APP + 30)

#define C_BG    RGB(13, 15, 18)
#define C_BAR   RGB(22, 25, 30)
#define C_FG    RGB(201, 209, 217)
#define C_DIM   RGB(107, 116, 128)
#define C_ACC   RGB(78, 201, 176)
#define C_TROU  RGB(42, 47, 55)
#define C_HOT   RGB(36, 41, 48)
#define C_RED   RGB(224, 84, 84)
/* fenetre Parametres : palette claire et geometrie */
#define N_BG    RGB(241, 245, 249)
#define N_CARD  RGB(255, 255, 255)
#define N_LINE  RGB(214, 222, 232)
#define N_TXT   RGB(30, 41, 59)
#define N_SUB   RGB(100, 116, 139)
#define N_TEAL  RGB(0, 150, 136)
#define N_ORANGE RGB(245, 140, 30)
#define N_RED   RGB(220, 60, 60)
#define N_GREEN RGB(22, 163, 74)
#define SP_SBW  S(220)
#define SP_BAN  S(92)
#define SP_W    S(1080)
#define SP_H    S(660)
#define SP_MARG S(20)
#define SP_BW   S(184)
#define SP_BX   (SP_W - SP_MARG - SP_BW)
#define SP_LX   (SP_SBW + SP_MARG)
#define SP_LW   (SP_BX - S(16) - SP_LX)
#define SP_LT   (SP_BAN + S(18))
#define SP_LH   (SP_H - SP_LT - SP_MARG)

static HINSTANCE hInst;
static HWND hMain, hVideo, hPanel, hPanelFs, hMgr, dlgOwner, hTop;
static HWND owner_w(void) { return hMgr ? hMgr : hMain; }
static wchar_t dlgPreName[256], dlgPreUrl[1100]; static int dlgNameRO;
static wchar_t chanTitle[256], selCat[96], selLang[48], selList[MAX_PATH];
static wchar_t netSrcName[96], netFolderName[260]; static int dlgPwd; static const wchar_t *dlgChkLbl;
#define NETMODE() (selList[0] == L'@')                      /* @DOSSIERS ou @RESEAUX */
static mpv_handle *mpv;
static HANDLE hThread;
static int dpi = 96;
static HFONT fUI, fMono, fSmall;
static int fullscreen = 0, tracksVisible = 1, barsShown = 1, menuOpen = 0, playing = 0;
static WINDOWPLACEMENT wpPrev = { sizeof(WINDOWPLACEMENT) };
static double gPos = -1, gDur = -1, gVol = 100;
static int gPause = 0, gMute = 0;
static int dragSeek = 0, dragVol = 0, hover = 0, dragImg = -1, imgV[4];       /* reglages image : luminosite, contraste, saturation, teinte (-100..100) */
static RECT rImgG[4], rImgS[4], rImgR;
static double seekFrac = 0;
static POINT lastPt; static DWORD lastMove;
static volatile int capRunning;
static HWND hViz; static int vizOn;
static void viz_update(int realVideo);

typedef struct { int id; wchar_t label[256]; int selected; } Trk;
static Trk aud[64], sub[64];
static int nAud, nSub, lastCount = -1;

static RECT rVid, rGear, rCam, rIptv, rIptvCfg, rLang, rCat, rChan, rSeek, rVol, rOpen, rPlay, rStop, rFs, rTog, rAud, rSub, rTime;
enum { H_NONE, H_SEEK, H_VOL, H_OPEN, H_PLAY, H_STOP, H_FS, H_TOG, H_AUD, H_SUB, H_GEAR, H_CAM, H_IPTV, H_IPTVCFG, H_LANG, H_CAT, H_CHAN, H_IMG0, H_IMG1, H_IMG2, H_IMG3, H_IMGRST };

static void inval(void);
static void iptv_menu(void), iptv_cfg_menu(void), lang_menu(void), cat_menu(void), chan_menu(void), settings_open(int page);
static void net_src_menu(void), net_browse(void), net_media_menu(void), net_manager(void), net_load(void);
static HWND cur_panel(void);
static void capture_open(void), cap_shutdown(void);
static int S(int x) { return MulDiv(x, dpi, 96); }

/* ---------- utilitaires ---------- */
static void inval(void) { InvalidateRect(hPanel, NULL, FALSE); if (hPanelFs) InvalidateRect(hPanelFs, NULL, FALSE); }
static HWND cur_panel(void) { return fullscreen ? hPanelFs : hPanel; }
static void u8w(const char *s, wchar_t *o, int n) { if (!MultiByteToWideChar(CP_UTF8, 0, s, -1, o, n)) o[0] = 0; }
static void w8(const wchar_t *s, char *o, int n) { if (!WideCharToMultiByte(CP_UTF8, 0, s, -1, o, n, NULL, NULL)) o[0] = 0; }

static void cmd(const char *a, const char *b, const char *c, const char *d) {
    const char *v[6] = { a, b, c, d, NULL, NULL };
    p_command(mpv, v);
}

static int camPrev;                                    /* apercu camera en cours dans le lecteur (defini plus bas) */
static int netPlActive;                                                /* lecture continue d'un dossier reseau en cours */
static void load_file(const wchar_t *path) {
    char u[2048]; w8(path, u, sizeof u); chanTitle[0] = 0; camPrev = 0; netPlActive = 0;
    p_set_property_string(mpv, "demuxer-lavf-o", ""); p_set_property_string(mpv, "untimed", "no"); p_set_property_string(mpv, "cache", "auto");   /* remet a zero les reglages de l'apercu camera */
    cmd("loadfile", u, "replace", NULL);
    p_set_property_string(mpv, "pause", "no");
}

static int tprop(int i, const char *k, char *out, int n) {
    char name[96]; snprintf(name, sizeof name, "track-list/%d/%s", i, k);
    char *s = p_get_property_string(mpv, name);
    if (!s) { out[0] = 0; return 0; }
    strncpy(out, s, n - 1); out[n - 1] = 0; p_free(s); return 1;
}

static void app(wchar_t *d, const wchar_t *s) {
    size_t l = wcslen(d);
    if (l && l < 250) wcscat(d, L"  ·  ");
    wcsncat(d, s, 255 - wcslen(d));
}

static wchar_t vidLabel[256]; static int needBr;
static void fmt_br(double bps, wchar_t *o, int n) {            /* debit lisible */
    if (bps >= 1e6) _snwprintf(o, n - 1, L"%.1f Mb/s", bps / 1e6); else _snwprintf(o, n - 1, L"%d kb/s", (int)(bps / 1000 + 0.5)); o[n - 1] = 0;
}
static double live_br(const char *prop) { char *v = p_get_property_string(mpv, prop); double d = v ? atof(v) : 0; if (v) p_free(v); return d; }
static void refresh_tracks(void) {
    nAud = nSub = 0; vidLabel[0] = 0; needBr = 0;
    char b[512];
    if (!tprop(0, "id", b, sizeof b) && 0) {}
    char *cs = p_get_property_string(mpv, "track-list/count");
    int cnt = cs ? atoi(cs) : 0; if (cs) p_free(cs);
    lastCount = cnt; int realVideo = 0, hasArt = 0;
    for (int i = 0; i < cnt; i++) {
        char type[16], id[16], lang[64], title[256], codec[32], ch[16], selc[8];
        tprop(i, "type", type, sizeof type);
        int isA = !strcmp(type, "audio"), isS = !strcmp(type, "sub");
        if (!strcmp(type, "video")) {
            char al[8], sc[8]; tprop(i, "albumart", al, sizeof al); tprop(i, "selected", sc, sizeof sc);
            if (!strcmp(al, "yes")) hasArt = 1;                             /* jaquette integree au fichier audio */
            if (strcmp(al, "yes")) {
                realVideo = 1;
                if (!vidLabel[0] && (!strcmp(sc, "yes") || 1)) {                /* piste video : codec, taille, images/s, debit */
                    char cd[32], dw[16], dh[16], fp[32], br[32]; wchar_t w[64], lab[256] = L"";
                    tprop(i, "codec", cd, sizeof cd); tprop(i, "demux-w", dw, sizeof dw); tprop(i, "demux-h", dh, sizeof dh);
                    tprop(i, "demux-fps", fp, sizeof fp); tprop(i, "demux-bitrate", br, sizeof br);
                    if (cd[0]) { u8w(cd, w, 64); CharUpperW(w); app(lab, w); }
                    int W = atoi(dw), Hh = atoi(dh);
                    if (!W || !Hh) { char *a = p_get_property_string(mpv, "video-params/w"), *b = p_get_property_string(mpv, "video-params/h"); W = a ? atoi(a) : 0; Hh = b ? atoi(b) : 0; if (a) p_free(a); if (b) p_free(b); }
                    if (W && Hh) { _snwprintf(w, 63, L"%dx%d", W, Hh); w[63] = 0; app(lab, w); }
                    double f = atof(fp); if (f > 1) { if (fabs(f - floor(f + 0.5)) < 0.02) _snwprintf(w, 63, L"%d i/s", (int)(f + 0.5)); else _snwprintf(w, 63, L"%.2f i/s", f); w[63] = 0; app(lab, w); }
                    double bps = atof(br); if (bps <= 0) bps = live_br("video-bitrate");
                    if (bps > 0) { fmt_br(bps, w, 64); app(lab, w); } else needBr = 1;
                    wcsncpy(vidLabel, lab, 255);
                }
            }
        }
        if (!isA && !isS) continue;
        tprop(i, "id", id, sizeof id); tprop(i, "lang", lang, sizeof lang);
        tprop(i, "title", title, sizeof title); tprop(i, "codec", codec, sizeof codec);
        tprop(i, "demux-channel-count", ch, sizeof ch); tprop(i, "selected", selc, sizeof selc);
        Trk t; memset(&t, 0, sizeof t);
        t.id = atoi(id); t.selected = !strcmp(selc, "yes");
        wchar_t w[256], lab[256]; _snwprintf(lab, 255, L"#%d", t.id); lab[255] = 0;
        if (lang[0]) { u8w(lang, w, 256); app(lab, w); }
        if (codec[0]) { u8w(codec, w, 256); CharUpperW(w); app(lab, w); }
        if (isA && ch[0]) {
            int c = atoi(ch);
            const wchar_t *s = c == 1 ? L"mono" : c == 2 ? L"2.0" : c == 6 ? L"5.1" : c == 8 ? L"7.1" : NULL;
            if (s) app(lab, s); else { _snwprintf(w, 255, L"%dch", c); w[255] = 0; app(lab, w); }
        }
        if (isA) {                                                   /* debit audio */
            char br[32]; tprop(i, "demux-bitrate", br, sizeof br); double bps = atof(br);
            if (bps <= 0 && t.selected) bps = live_br("audio-bitrate");
            if (bps > 0) { fmt_br(bps, w, 64); app(lab, w); } else if (t.selected) needBr = 1;
        }
        if (title[0]) { u8w(title, w, 256); app(lab, w); }
        wcsncpy(t.label, lab, 255);
        if (isA && nAud < 64) aud[nAud++] = t;
        if (isS && nSub < 64) sub[nSub++] = t;
    }
    viz_update(realVideo || hasArt);                                  /* jaquette presente : on l'affiche a la place de l'animation */
    inval();
}

/* ---------- mise en page ---------- */
static int panel_height(void) { return (tracksVisible ? S(62) : 0) + S(64); }

static void place_viz(int y, int w, int h) { if (hViz) SetWindowPos(hViz, HWND_TOP, 0, y, w, h, SWP_NOACTIVATE | ((vizOn || !playing) ? SWP_SHOWWINDOW : SWP_HIDEWINDOW)); }
static void do_layout(void) {
    RECT rc; GetClientRect(hMain, &rc);
    int w = rc.right, h = rc.bottom, ph = panel_height(); if (ph > h) ph = h;
    if (fullscreen) {                         /* mode TV : la vidéo occupe tout l'écran */
        ShowWindow(hPanel, SW_HIDE);
        if (hTop) ShowWindow(hTop, SW_HIDE);
        SetWindowPos(hVideo, NULL, 0, 0, w, h, SWP_NOZORDER); place_viz(0, w, h);
        if (barsShown) {
            POINT p = { 0, h - ph }; ClientToScreen(hMain, &p);
            SetWindowPos(hPanelFs, HWND_TOPMOST, p.x, p.y, w, ph, SWP_NOACTIVATE | SWP_SHOWWINDOW);
        } else ShowWindow(hPanelFs, SW_HIDE);
    } else {
        if (hPanelFs) ShowWindow(hPanelFs, SW_HIDE);
        int th = S(34); if (th > h - ph) th = 0;                          /* barre superieure : info FFmpeg + parametres */
        if (hTop) SetWindowPos(hTop, HWND_TOP, 0, 0, w, th, SWP_NOACTIVATE | (th ? SWP_SHOWWINDOW : SWP_HIDEWINDOW));
        SetWindowPos(hVideo, NULL, 0, th, w, h - ph - th, SWP_NOZORDER); place_viz(th, w, h - ph - th);
        SetWindowPos(hPanel, NULL, 0, h - ph, w, ph, SWP_NOZORDER | SWP_SHOWWINDOW);
    }
}

static void calc_rects(int w) {
    int th = tracksVisible ? S(62) : 0, y0 = th, by = y0 + S(26), bs = S(34);
    { int ry0 = S(34), ry1 = S(62), gp = S(14), rw = S(26), gw = (w - 2 * S(10) - rw - 4 * gp) / 4, lw = gw >= S(215) ? S(84) : S(44);
      for (int k = 0; k < 4; k++) { SetRect(&rImgG[k], S(10) + k * (gw + gp), ry0, S(10) + k * (gw + gp) + gw, ry1); SetRect(&rImgS[k], rImgG[k].left + lw, ry0 + S(5), rImgG[k].right - S(34), ry1 - S(5)); }
      SetRect(&rImgR, w - S(10) - rw, ry0 + S(3), w - S(10), ry1 - S(3)); }
    { int g = S(6), cw = (w - 2 * S(10) - 2 * g) / 3;                 /* VIDEO | AUDIO | SOUS-TITRES */
      SetRect(&rVid, S(10), S(5), S(10) + cw, S(29)); SetRect(&rAud, rVid.right + g, S(5), rVid.right + g + cw, S(29)); SetRect(&rSub, rAud.right + g, S(5), w - S(10), S(29)); }
    SetRect(&rSeek, S(12), y0 + S(6), w - S(12), y0 + S(22));
    SetRect(&rOpen, S(6), by, S(6) + bs, by + bs);
    SetRect(&rPlay, rOpen.right + S(2), by, rOpen.right + S(2) + bs, by + bs);
    SetRect(&rStop, rPlay.right + S(2), by, rPlay.right + S(2) + bs, by + bs);
    SetRect(&rTime, rStop.right + S(12), by, rStop.right + S(142), by + bs);
    SetRect(&rTog, w - S(6) - bs, by, w - S(6), by + bs);
    SetRect(&rFs, rTog.left - S(2) - bs, by, rTog.left - S(2), by + bs);
    SetRect(&rVol, rFs.left - S(16) - S(100), by + S(10), rFs.left - S(16), by + bs - S(10));
    {   /* IPTV [fleche] [categorie] [chaine] : centre entre le temps et le volume */
        SetRect(&rGear, 0, 0, 0, 0);                                    /* l'engrenage est maintenant dans la barre du haut */
        SetRect(&rCam, rTime.right + S(2), by, rTime.right + S(2) + bs, by + bs);
        int gl = rCam.right + S(6), gr = rVol.left - S(48), bw = S(124), cfg = 0;
        int avail = gr - gl, cw = (avail - bw - cfg - S(20)) / 3;
        if (cw > S(190)) cw = S(190); if (cw < S(60)) cw = S(60);
        int total = bw + cfg + S(8) + cw * 3 + S(12), x = gl + (avail - total) / 2; if (x < gl) x = gl;
        SetRect(&rIptv, x, by, x + bw, by + bs);
        SetRect(&rIptvCfg, rIptv.right, by, rIptv.right + cfg, by + bs);
        SetRect(&rLang, rIptvCfg.right + S(8), by + S(5), rIptvCfg.right + S(8) + cw, by + bs - S(5));
        SetRect(&rCat, rLang.right + S(6), by + S(5), rLang.right + S(6) + cw, by + bs - S(5));
        SetRect(&rChan, rCat.right + S(6), by + S(5), rCat.right + S(6) + cw, by + bs - S(5));
    }
}

/* ---------- dessin ---------- */
static void fill(HDC dc, const RECT *r, COLORREF c) {
    SetDCBrushColor(dc, c); FillRect(dc, r, (HBRUSH)GetStockObject(DC_BRUSH));
}
static void frect(HDC dc, int l, int t, int r, int b, COLORREF c) { RECT x = { l, t, r, b }; fill(dc, &x, c); }
static void poly(HDC dc, POINT *p, int n, COLORREF c) {
    SetDCBrushColor(dc, c); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN));
    Polygon(dc, p, n);
}
static void text(HDC dc, const wchar_t *s, RECT *r, COLORREF c, HFONT f, UINT fl) {
    SetBkMode(dc, TRANSPARENT); SetTextColor(dc, c); SelectObject(dc, f);
    DrawTextW(dc, s, -1, r, fl | DT_SINGLELINE | DT_VCENTER | DT_NOPREFIX);
}
static void fmt_time(double t, wchar_t *o) {
    if (t < 0) { wcscpy(o, L"--:--"); return; }
    int s = (int)t, h = s / 3600, m = (s % 3600) / 60; s %= 60;
    if (h) _snwprintf(o, 31, L"%d:%02d:%02d", h, m, s); else _snwprintf(o, 31, L"%02d:%02d", m, s);
}
static void bar(HDC dc, RECT *r, double f, COLORREF fillc, int th, int knob) {
    int cy = (r->top + r->bottom) / 2;
    frect(dc, r->left, cy - th / 2, r->right, cy - th / 2 + th, C_TROU);
    int x = r->left + (int)((r->right - r->left) * f);
    frect(dc, r->left, cy - th / 2, x, cy - th / 2 + th, fillc);
    SetDCBrushColor(dc, C_FG); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN));
    Ellipse(dc, x - knob, cy - knob, x + knob, cy + knob);
}
static void hoverbg(HDC dc, RECT *r, int id) { if (hover == id) fill(dc, r, C_HOT); }

static void chip(HDC dc, RECT *r, const wchar_t *name, int nameW, const wchar_t *val, int id) {
    fill(dc, r, hover == id ? C_TROU : C_HOT);
    RECT t = *r; t.left += S(8); text(dc, name, &t, C_DIM, fSmall, DT_LEFT);
    t = *r; t.left += S(8) + nameW; t.right -= S(22); text(dc, val, &t, C_FG, fUI, DT_LEFT | DT_END_ELLIPSIS);
    int cx = r->right - S(12), cy = (r->top + r->bottom) / 2;
    POINT p[3] = { { cx - S(4), cy - S(2) }, { cx + S(4), cy - S(2) }, { cx, cy + S(3) } }; poly(dc, p, 3, C_ACC);
}

static void chip2(HDC dc, RECT *r, const wchar_t *t, int dim, int id) {
    fill(dc, r, hover == id ? C_TROU : C_HOT);
    RECT x = *r; x.left += S(8); x.right -= S(22); text(dc, t, &x, dim ? C_DIM : C_FG, fUI, DT_LEFT | DT_END_ELLIPSIS);
    int cx = r->right - S(12), cy = (r->top + r->bottom) / 2;
    POINT p[3] = { { cx - S(4), cy - S(2) }, { cx + S(4), cy - S(2) }, { cx, cy + S(3) } }; poly(dc, p, 3, C_ACC);
}

static void paint_panel(HDC dc, int w, int h) {
    RECT all = { 0, 0, w, h }; fill(dc, &all, C_BAR);
    calc_rects(w);
    if (tracksVisible) {
        RECT sep = { 0, S(33), w, S(34) }; fill(dc, &sep, C_BG);
        RECT sep2 = { 0, S(61), w, S(62) }; fill(dc, &sep2, C_BG);
        { static const wchar_t *LF[4] = { L"LUMINOSITÉ", L"CONTRASTE", L"SATURATION", L"TEINTE" }, *LS[4] = { L"LUM.", L"CONT.", L"SAT.", L"TEINTE" };
          for (int k = 0; k < 4; k++) {
              RECT g = rImgG[k], t = g; t.right = rImgS[k].left - S(4); text(dc, (rImgS[k].left - g.left) > S(60) ? LF[k] : LS[k], &t, C_DIM, fSmall, DT_LEFT);
              RECT sl = rImgS[k]; int cy = (sl.top + sl.bottom) / 2, cx = (sl.left + sl.right) / 2, x = sl.left + (int)((sl.right - sl.left) * (imgV[k] + 100) / 200.0);
              frect(dc, sl.left, cy - 1, sl.right, cy + 2, C_TROU); frect(dc, cx - 1, cy - S(4), cx + 1, cy + S(5), C_DIM);                 /* repere du zero */
              if (x >= cx) frect(dc, cx, cy - 1, x, cy + 2, C_ACC); else frect(dc, x, cy - 1, cx, cy + 2, C_ACC);
              SetDCBrushColor(dc, hover == H_IMG0 + k || dragImg == k ? C_ACC : C_FG); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN));
              Ellipse(dc, x - S(5), cy - S(5), x + S(5), cy + S(5));
              wchar_t v[12]; _snwprintf(v, 11, imgV[k] > 0 ? L"+%d" : L"%d", imgV[k]); v[11] = 0; RECT vr = { sl.right + S(4), g.top, g.right, g.bottom }; text(dc, v, &vr, imgV[k] ? C_FG : C_DIM, fSmall, DT_RIGHT);
          }
          fill(dc, &rImgR, hover == H_IMGRST ? C_TROU : C_HOT); text(dc, L"↺", &rImgR, C_ACC, fUI, DT_CENTER); }
        const wchar_t *a = L"—", *s = L"Désactivés";
        for (int i = 0; i < nAud; i++) if (aud[i].selected) a = aud[i].label;
        for (int i = 0; i < nSub; i++) if (sub[i].selected) s = sub[i].label;
        { fill(dc, &rVid, C_HOT); RECT t = rVid; t.left += S(8); text(dc, L"VIDÉO", &t, C_DIM, fSmall, DT_LEFT);
          t = rVid; t.left += S(8) + S(48); t.right -= S(8); text(dc, vidLabel[0] ? vidLabel : L"—", &t, C_FG, fUI, DT_LEFT | DT_END_ELLIPSIS); }
        chip(dc, &rAud, L"AUDIO", S(52), a, H_AUD);
        chip(dc, &rSub, L"SOUS-TITRES", S(86), s, H_SUB);
    }
    /* seek */
    double f = dragSeek ? seekFrac : (gDur > 0 && gPos >= 0 ? gPos / gDur : 0);
    if (f < 0) f = 0; if (f > 1) f = 1;
    bar(dc, &rSeek, f, C_ACC, S(3), S(6));
    /* boutons */
    hoverbg(dc, &rOpen, H_OPEN); hoverbg(dc, &rPlay, H_PLAY); hoverbg(dc, &rStop, H_STOP);
    hoverbg(dc, &rFs, H_FS); hoverbg(dc, &rTog, H_TOG);
    int cx = (rOpen.left + rOpen.right) / 2, cy = (rOpen.top + rOpen.bottom) / 2;
    POINT e[3] = { { cx, cy - S(7) }, { cx - S(8), cy + S(1) }, { cx + S(8), cy + S(1) } }; poly(dc, e, 3, C_FG);
    frect(dc, cx - S(8), cy + S(4), cx + S(8), cy + S(7), C_FG);
    cx = (rPlay.left + rPlay.right) / 2; cy = (rPlay.top + rPlay.bottom) / 2;
    if (gPause || !playing) { POINT p[3] = { { cx - S(4), cy - S(8) }, { cx - S(4), cy + S(8) }, { cx + S(8), cy } }; poly(dc, p, 3, C_ACC); }
    else { frect(dc, cx - S(6), cy - S(7), cx - S(2), cy + S(7), C_ACC); frect(dc, cx + S(2), cy - S(7), cx + S(6), cy + S(7), C_ACC); }
    cx = (rStop.left + rStop.right) / 2; cy = (rStop.top + rStop.bottom) / 2;
    frect(dc, cx - S(5), cy - S(5), cx + S(5), cy + S(5), C_FG);
    cx = (rFs.left + rFs.right) / 2; cy = (rFs.top + rFs.bottom) / 2;
    { int a = S(8), b = S(6), l = S(5), t = S(2);
      frect(dc, cx - a, cy - b, cx - a + l, cy - b + t, C_FG); frect(dc, cx - a, cy - b, cx - a + t, cy - b + l, C_FG);
      frect(dc, cx + a - l, cy - b, cx + a, cy - b + t, C_FG); frect(dc, cx + a - t, cy - b, cx + a, cy - b + l, C_FG);
      frect(dc, cx - a, cy + b - t, cx - a + l, cy + b, C_FG); frect(dc, cx - a, cy + b - l, cx - a + t, cy + b, C_FG);
      frect(dc, cx + a - l, cy + b - t, cx + a, cy + b, C_FG); frect(dc, cx + a - t, cy + b - l, cx + a, cy + b, C_FG); }
    cx = (rTog.left + rTog.right) / 2; cy = (rTog.top + rTog.bottom) / 2;
    if (tracksVisible) { POINT p[3] = { { cx - S(6), cy - S(3) }, { cx + S(6), cy - S(3) }, { cx, cy + S(4) } }; poly(dc, p, 3, C_FG); }
    else { POINT p[3] = { { cx - S(6), cy + S(3) }, { cx + S(6), cy + S(3) }, { cx, cy - S(4) } }; poly(dc, p, 3, C_ACC); }
    /* temps */
    wchar_t a[32], b[32], tt[80];
    double shown = dragSeek ? seekFrac * gDur : gPos;
    fmt_time(shown, a); fmt_time(gDur, b); _snwprintf(tt, 79, L"%s / %s", a, b); tt[79] = 0;
    text(dc, tt, &rTime, C_DIM, fMono, DT_LEFT);
    /* camera : capture ecran */
    hoverbg(dc, &rCam, H_CAM);
    { int cx = (rCam.left + rCam.right) / 2, cy = (rCam.top + rCam.bottom) / 2; COLORREF kc = hover == H_CAM ? C_ACC : C_FG;
      frect(dc, cx - S(10), cy - S(6), cx + S(4), cy + S(7), kc);
      POINT kt[4] = { { cx + S(5), cy - S(1) }, { cx + S(11), cy - S(5) }, { cx + S(11), cy + S(6) }, { cx + S(5), cy + S(2) } }; poly(dc, kt, 4, kc);
      COLORREF dotc = capRunning ? (((GetTickCount() / 500) % 2) ? C_BAR : C_RED) : (hover == H_CAM ? C_HOT : C_BAR);
      SetDCBrushColor(dc, dotc); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN));
      Ellipse(dc, cx - S(7), cy - S(3), cx - S(1), cy + S(4)); }
    /* IPTV : bouton (chaines enregistrees) + fleche (configuration) + categorie + chaine */
    hoverbg(dc, &rIptv, H_IPTV);
    { wchar_t lb[MAX_PATH]; const wchar_t *t = L"Iptv/NetWork";
      if (selList[0]) { if (NETMODE()) wcscpy(lb, !wcscmp(selList, L"@DOSSIERS") ? L"Dossiers" : L"R\u00e9seaux"); else if (!_wcsicmp(selList, MYFILE)) wcscpy(lb, L"Mes cha\u00eenes"); else { wcscpy(lb, selList); wchar_t *d = wcsrchr(lb, L'.'); if (d) *d = 0; } t = lb; }
      RECT tr = rIptv; tr.left += S(4); tr.right -= S(4); text(dc, t, &tr, selList[0] ? C_ACC : C_FG, fUI, DT_CENTER | DT_END_ELLIPSIS); }
    if (NETMODE()) {
        chip2(dc, &rLang, netSrcName[0] ? netSrcName : L"Source", !netSrcName[0], H_LANG);
        chip2(dc, &rCat, netFolderName[0] ? netFolderName : L"Dossier", !netFolderName[0], H_CAT);
        chip2(dc, &rChan, chanTitle[0] ? chanTitle : L"M\u00e9dia", !chanTitle[0], H_CHAN);
    } else {
    chip2(dc, &rLang, selLang[0] ? selLang : L"Langue", !selLang[0], H_LANG);
    chip2(dc, &rCat, selCat[0] ? selCat : L"Cat\u00e9gorie", !selCat[0], H_CAT);
    chip2(dc, &rChan, chanTitle[0] ? chanTitle : L"Cha\u00eene", !chanTitle[0], H_CHAN);
    }
    /* volume */
    RECT lv = { rVol.left - S(34), rVol.top, rVol.left - S(6), rVol.bottom };
    text(dc, L"VOL", &lv, C_DIM, fSmall, DT_RIGHT);
    bar(dc, &rVol, gVol / 130.0, gMute ? C_DIM : C_ACC, S(3), S(5));
}

static int hit(int x, int y) {
    POINT p = { x, y };
    if (tracksVisible && PtInRect(&rAud, p)) return H_AUD;
    if (tracksVisible && PtInRect(&rSub, p)) return H_SUB;
    if (tracksVisible) {
        if (PtInRect(&rImgR, p)) return H_IMGRST;
        for (int k = 0; k < 4; k++) { RECT r = rImgS[k]; r.left -= S(6); r.right += S(6); r.top -= S(4); r.bottom += S(4); if (PtInRect(&r, p)) return H_IMG0 + k; }
    }
    RECT sk = rSeek; sk.top -= S(4); sk.bottom += S(4);
    if (PtInRect(&sk, p)) return H_SEEK;
    RECT v = rVol; v.top -= S(6); v.bottom += S(6);
    if (PtInRect(&v, p)) return H_VOL;
    if (PtInRect(&rOpen, p)) return H_OPEN; if (PtInRect(&rPlay, p)) return H_PLAY;
    if (PtInRect(&rStop, p)) return H_STOP; if (PtInRect(&rFs, p)) return H_FS;
    if (PtInRect(&rTog, p)) return H_TOG;
    if (PtInRect(&rGear, p)) return H_GEAR; if (PtInRect(&rCam, p)) return H_CAM; if (PtInRect(&rIptv, p)) return H_IPTV; if (PtInRect(&rIptvCfg, p)) return H_IPTVCFG;
    if (PtInRect(&rLang, p)) return H_LANG; if (PtInRect(&rCat, p)) return H_CAT; if (PtInRect(&rChan, p)) return H_CHAN;
    return H_NONE;
}

/* ---------- actions ---------- */
static void toggle_pause(void) { cmd("cycle", "pause", NULL, NULL); }
static void toggle_tracks(void) { tracksVisible = !tracksVisible; do_layout(); inval(); }

static void toggle_fs(void) {
    if (!fullscreen) {
        GetWindowPlacement(hMain, &wpPrev);
        MONITORINFO mi = { sizeof mi }; GetMonitorInfo(MonitorFromWindow(hMain, MONITOR_DEFAULTTONEAREST), &mi);
        LONG_PTR st = GetWindowLongPtr(hMain, GWL_STYLE);
        SetWindowLongPtr(hMain, GWL_STYLE, st & ~WS_OVERLAPPEDWINDOW);
        fullscreen = 1; barsShown = 0; lastMove = 0; GetCursorPos(&lastPt);
        SetWindowPos(hMain, HWND_TOP, mi.rcMonitor.left, mi.rcMonitor.top,
                     mi.rcMonitor.right - mi.rcMonitor.left, mi.rcMonitor.bottom - mi.rcMonitor.top,
                     SWP_NOOWNERZORDER | SWP_FRAMECHANGED);
    } else {
        fullscreen = 0; barsShown = 1;
        SetWindowLongPtr(hMain, GWL_STYLE, GetWindowLongPtr(hMain, GWL_STYLE) | WS_OVERLAPPEDWINDOW);
        SetWindowPlacement(hMain, &wpPrev);
        SetWindowPos(hMain, NULL, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOOWNERZORDER | SWP_FRAMECHANGED);
    }
    do_layout();
}

static void open_dialog(void) {
    wchar_t buf[4096] = L"";
    OPENFILENAMEW o; memset(&o, 0, sizeof o);
    o.lStructSize = sizeof o; o.hwndOwner = hMain; o.lpstrFile = buf; o.nMaxFile = 4096;
    o.lpstrFilter = L"Médias\0*.mkv;*.mp4;*.avi;*.mov;*.webm;*.ts;*.m2ts;*.mts;*.mpg;*.mpeg;*.vob;*.wmv;*.flv;*.m4v;*.3gp;*.ogv;"
                    L"*.ac3;*.eac3;*.dts;*.thd;*.flac;*.mp3;*.aac;*.m4a;*.ogg;*.opus;*.wav;*.wma;*.mka;*.aiff;*.ape;*.wv\0"
                    L"Tous les fichiers\0*.*\0";
    o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_EXPLORER;
    if (GetOpenFileNameW(&o)) load_file(buf);
}

static void pick_menu(int audio) {
    HMENU m = CreatePopupMenu();
    Trk *arr = audio ? aud : sub; int n = audio ? nAud : nSub, any = 0;
    if (!audio) AppendMenuW(m, MF_STRING, 3000, L"Désactivés");
    for (int i = 0; i < n; i++) {
        wchar_t t[600]; int k = 0;
        for (const wchar_t *p = arr[i].label; *p && k < 590; p++) { t[k++] = *p; if (*p == L'&') t[k++] = L'&'; }
        t[k] = 0;
        AppendMenuW(m, MF_STRING | (arr[i].selected ? MF_CHECKED : 0), (audio ? 1000 : 2000) + i, t);
        if (arr[i].selected) any = 1;
    }
    if (!audio) CheckMenuItem(m, 3000, MF_BYCOMMAND | (any ? MF_UNCHECKED : MF_CHECKED));
    if (audio && n == 0) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune piste audio");
    RECT r = audio ? rAud : rSub; POINT p = { r.left, r.top }; ClientToScreen(cur_panel(), &p);
    menuOpen = 1;
    int c = TrackPopupMenu(m, TPM_BOTTOMALIGN | TPM_LEFTALIGN | TPM_RETURNCMD, p.x, p.y - S(2), 0, cur_panel(), NULL);
    menuOpen = 0; DestroyMenu(m);
    char v[16];
    if (c >= 1000 && c < 1100) { snprintf(v, sizeof v, "%d", aud[c - 1000].id); p_set_property_string(mpv, "aid", v); }
    else if (c >= 2000 && c < 2100) { snprintf(v, sizeof v, "%d", sub[c - 2000].id); p_set_property_string(mpv, "sid", v); }
    else if (c == 3000) p_set_property_string(mpv, "sid", "no");
    if (c) { Sleep(30); refresh_tracks(); }
    SetFocus(hMain);
}

static const char *IMGP[4] = { "brightness", "contrast", "saturation", "hue" };
static void img_apply(int k) { char v[16]; snprintf(v, sizeof v, "%d", imgV[k]); p_set_property_string(mpv, IMGP[k], v); }
static void set_img_x(int k, int x) {
    double f = (double)(x - rImgS[k].left) / (rImgS[k].right - rImgS[k].left); if (f < 0) f = 0; if (f > 1) f = 1;
    int v = (int)(f * 200 + 0.5) - 100; if (v > -4 && v < 4) v = 0;                /* aimant sur 0 */
    if (v != imgV[k]) { imgV[k] = v; img_apply(k); }
}
static void img_reset(int k) { imgV[k] = 0; img_apply(k); }
static void set_vol_x(int x) {
    double f = (double)(x - rVol.left) / (rVol.right - rVol.left);
    if (f < 0) f = 0; if (f > 1) f = 1;
    char v[32]; snprintf(v, sizeof v, "%.0f", f * 130); gVol = f * 130; gMute = 0;
    p_set_property_string(mpv, "mute", "no"); p_set_property_string(mpv, "volume", v);
}
static void set_seek_x(int x) {
    seekFrac = (double)(x - rSeek.left) / (rSeek.right - rSeek.left);
    if (seekFrac < 0) seekFrac = 0; if (seekFrac > 1) seekFrac = 1;
}


/* ================= IPTV ================= */
static int nChans, nFiles, nCats;
static wchar_t cats[512][96];
static int nLangs;
static wchar_t langs[64][40];
static int nChansRef(void) { return nChans; }
static int migrate_playlists(void);
static void save_sel(void);
typedef struct { wchar_t name[128]; wchar_t group[96]; wchar_t lang[40]; char url[1024]; int file; } Chan;
#define MAXCH 40000
static Chan *chans; static int capChans;
static int ensure_cap(void) {
    if (nChansRef() < capChans) return 1;
    int nc = capChans ? capChans * 2 : 2048; if (nc > MAXCH) nc = MAXCH;
    if (nChansRef() >= nc) return 0;
    Chan *p = (Chan *)realloc(chans, (size_t)nc * sizeof(Chan)); if (!p) return 0;
    chans = p; capChans = nc; return 1;
}

static wchar_t fileNames[64][MAX_PATH];
static wchar_t iptvDir[MAX_PATH];

static void iptv_init_dir(void) {
    GetModuleFileNameW(NULL, iptvDir, MAX_PATH);
    wchar_t *p = wcsrchr(iptvDir, L'\\'); if (p) *p = 0;
    wcscat(iptvDir, L"\\iptv");
    CreateDirectoryW(iptvDir, NULL);
}

static char *read_all(const wchar_t *path) {
    HANDLE f = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL);
    if (f == INVALID_HANDLE_VALUE) return NULL;
    DWORD sz = GetFileSize(f, NULL), rd = 0;
    char *b = (char *)malloc(sz + 2);
    if (!b) { CloseHandle(f); return NULL; }
    ReadFile(f, b, sz, &rd, NULL); b[rd] = 0; CloseHandle(f); return b;
}


static const struct { const char *k; const wchar_t *v; } LANGN[] = {
    {"french", L"Français"}, {"fra", L"Français"}, {"fre", L"Français"}, {"fr", L"Français"},
    {"english", L"Anglais"}, {"eng", L"Anglais"}, {"en", L"Anglais"}, {"spanish", L"Espagnol"}, {"spa", L"Espagnol"}, {"es", L"Espagnol"},
    {"german", L"Allemand"}, {"deu", L"Allemand"}, {"ger", L"Allemand"}, {"de", L"Allemand"}, {"italian", L"Italien"}, {"ita", L"Italien"}, {"it", L"Italien"},
    {"portuguese", L"Portugais"}, {"por", L"Portugais"}, {"pt", L"Portugais"}, {"arabic", L"Arabe"}, {"ara", L"Arabe"}, {"ar", L"Arabe"},
    {"dutch", L"Néerlandais"}, {"nld", L"Néerlandais"}, {"nl", L"Néerlandais"}, {"russian", L"Russe"}, {"rus", L"Russe"}, {"ru", L"Russe"},
    {"turkish", L"Turc"}, {"tur", L"Turc"}, {"tr", L"Turc"}, {"polish", L"Polonais"}, {"pol", L"Polonais"}, {"chinese", L"Chinois"}, {"zho", L"Chinois"},
    {"japanese", L"Japonais"}, {"jpn", L"Japonais"}, {"korean", L"Coréen"}, {"kor", L"Coréen"}, {"hindi", L"Hindi"}, {"hin", L"Hindi"},
    {"greek", L"Grec"}, {"ell", L"Grec"}, {"romanian", L"Roumain"}, {"ron", L"Roumain"}, {"swedish", L"Suédois"}, {"ukrainian", L"Ukrainien"},
    {"hebrew", L"Hébreu"}, {"persian", L"Persan"}, {"urdu", L"Ourdou"}, {"indonesian", L"Indonésien"}, {"thai", L"Thaï"}, {"vietnamese", L"Vietnamien"},
    {"czech", L"Tchèque"}, {"hungarian", L"Hongrois"}, {"danish", L"Danois"}, {"norwegian", L"Norvégien"}, {"finnish", L"Finnois"}, {NULL, NULL} };
static const struct { const char *cc; const wchar_t *v; } CTRY[] = {
    {"fr", L"Français"}, {"us", L"Anglais"}, {"uk", L"Anglais"}, {"gb", L"Anglais"}, {"au", L"Anglais"}, {"nz", L"Anglais"}, {"ie", L"Anglais"},
    {"de", L"Allemand"}, {"at", L"Allemand"}, {"es", L"Espagnol"}, {"mx", L"Espagnol"}, {"ar", L"Espagnol"}, {"cl", L"Espagnol"}, {"co", L"Espagnol"},
    {"pe", L"Espagnol"}, {"ve", L"Espagnol"}, {"uy", L"Espagnol"}, {"it", L"Italien"}, {"pt", L"Portugais"}, {"br", L"Portugais"}, {"nl", L"Néerlandais"},
    {"ru", L"Russe"}, {"tr", L"Turc"}, {"pl", L"Polonais"}, {"ro", L"Roumain"}, {"gr", L"Grec"}, {"se", L"Suédois"}, {"no", L"Norvégien"},
    {"dk", L"Danois"}, {"fi", L"Finnois"}, {"cz", L"Tchèque"}, {"hu", L"Hongrois"}, {"ua", L"Ukrainien"}, {"jp", L"Japonais"}, {"kr", L"Coréen"},
    {"cn", L"Chinois"}, {"tw", L"Chinois"}, {"hk", L"Chinois"}, {"sa", L"Arabe"}, {"ae", L"Arabe"}, {"eg", L"Arabe"}, {"ma", L"Arabe"}, {"dz", L"Arabe"},
    {"tn", L"Arabe"}, {"iq", L"Arabe"}, {"sy", L"Arabe"}, {"lb", L"Arabe"}, {"jo", L"Arabe"}, {"kw", L"Arabe"}, {"qa", L"Arabe"}, {"il", L"Hébreu"},
    {"ir", L"Persan"}, {"pk", L"Ourdou"}, {"id", L"Indonésien"}, {"th", L"Thaï"}, {"vn", L"Vietnamien"}, {NULL, NULL} };

static void set_lang(Chan *c, const char *attr, const char *tid) {
    c->lang[0] = 0;
    if (attr[0]) {
        char a[64]; size_t i = 0; while (attr[i] && attr[i] != ';' && attr[i] != ',' && i < 63) { a[i] = (char)tolower((unsigned char)attr[i]); i++; }
        while (i && a[i - 1] == ' ') i--; a[i] = 0;
        const char *st = a; while (*st == ' ') st++;
        for (int k = 0; LANGN[k].k; k++) if (!strcmp(st, LANGN[k].k)) { wcscpy(c->lang, LANGN[k].v); return; }
        if (*st) { u8w(st, c->lang, 40); c->lang[0] = towupper(c->lang[0]); return; }
    }
    const char *d = strrchr(tid, '.');
    if (d) {
        char cc[4] = ""; int n = 0; for (d++; *d && *d != '@' && n < 3; d++) cc[n++] = (char)tolower((unsigned char)*d); cc[n] = 0;
        for (int k = 0; CTRY[k].cc; k++) if (!strcmp(cc, CTRY[k].cc)) { wcscpy(c->lang, CTRY[k].v); return; }
    }
}

static void parse_m3u(const wchar_t *path, int fileIdx) {
    char *buf = read_all(path); if (!buf) return;
    char *p = buf; if ((unsigned char)p[0] == 0xEF && (unsigned char)p[1] == 0xBB && (unsigned char)p[2] == 0xBF) p += 3;
    char name[256] = "", grp[256] = "", lng[128] = "", tid[160] = "";
    while (*p && ensure_cap()) {
        char *e = strchr(p, '\n'); size_t len = e ? (size_t)(e - p) : strlen(p);
        char line[1200]; if (len > 1199) len = 1199; memcpy(line, p, len); line[len] = 0;
        while (len && (line[len - 1] == '\r' || line[len - 1] == ' ' || line[len - 1] == '\t')) line[--len] = 0;
        p = e ? e + 1 : p + strlen(p);
        if (!len) continue;
        if (!strncmp(line, "#EXTINF", 7)) {
            grp[0] = lng[0] = tid[0] = 0;
            { char *x = strstr(line, "tvg-language=\""); if (x) { x += 14; char *q = strchr(x, '"'); if (q) { size_t l = (size_t)(q - x); if (l > 127) l = 127; memcpy(lng, x, l); lng[l] = 0; } } }
            { char *x = strstr(line, "tvg-id=\""); if (x) { x += 8; char *q = strchr(x, '"'); if (q) { size_t l = (size_t)(q - x); if (l > 159) l = 159; memcpy(tid, x, l); tid[l] = 0; } } }
            char *g = strstr(line, "group-title=\"");
            if (g) { g += 13; char *q = strchr(g, '"'); if (q) { size_t gl = (size_t)(q - g); if (gl > 255) gl = 255; memcpy(grp, g, gl); grp[gl] = 0; } }
            int inq = 0; char *c = NULL;
            for (char *q = line; *q; q++) { if (*q == '"') inq = !inq; else if (*q == ',' && !inq) { c = q; break; } }
            strncpy(name, c ? c + 1 : "", 255); name[255] = 0;
            char *q = name; while (*q == ' ') q++; memmove(name, q, strlen(q) + 1);
        } else if (line[0] != '#') {
            Chan *c = &chans[nChans++]; memset(c, 0, sizeof *c);
            strncpy(c->url, line, 1023); c->file = fileIdx;
            u8w(name[0] ? name : line, c->name, 128);
            if (grp[0]) u8w(grp, c->group, 96);
            set_lang(c, lng, tid); if (!c->lang[0]) wcscpy(c->lang, L"Non pr\u00e9cis\u00e9e");
            name[0] = 0; grp[0] = lng[0] = tid[0] = 0;
        }
    }
    free(buf);
}

static void build_cats(void);
static void load_channels_raw(void) {
    nChans = 0; nFiles = 0;
    wchar_t pat[MAX_PATH], full[MAX_PATH];
    wcscpy(fileNames[nFiles++], MYFILE);                 /* fichier personnel = index 0 */
    _snwprintf(full, MAX_PATH - 1, L"%s\\%s", iptvDir, MYFILE); full[MAX_PATH - 1] = 0;
    parse_m3u(full, 0);
    _snwprintf(pat, MAX_PATH - 1, L"%s\\*.m3u*", iptvDir); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd);
    if (h == INVALID_HANDLE_VALUE) return;
    do {
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
        if (!_wcsicmp(fd.cFileName, MYFILE) || nFiles >= 64) continue;
        wcscpy(fileNames[nFiles], fd.cFileName);
        _snwprintf(full, MAX_PATH - 1, L"%s\\%s", iptvDir, fd.cFileName); full[MAX_PATH - 1] = 0;
        parse_m3u(full, nFiles); nFiles++;
    } while (FindNextFileW(h, &fd));
    FindClose(h);
}

static int cat_cmp(const void *a, const void *b) {
    const wchar_t *x = (const wchar_t *)a, *y = (const wchar_t *)b;
    int mx = !wcscmp(x, L"Mes cha\u00eenes"), my = !wcscmp(y, L"Mes cha\u00eenes");
    if (mx != my) return mx ? -1 : 1;
    return _wcsicmp(x, y);
}
static int lang_cmp(const void *a, const void *b) {
    const wchar_t *x = (const wchar_t *)a, *y = (const wchar_t *)b;
    int mx = !wcscmp(x, L"Non pr\u00e9cis\u00e9e"), my = !wcscmp(y, L"Non pr\u00e9cis\u00e9e");
    if (mx != my) return mx ? 1 : -1;
    return _wcsicmp(x, y);
}
static int in_list(int i) { return !selList[0] || (chans[i].file >= 0 && chans[i].file < nFiles && !_wcsicmp(fileNames[chans[i].file], selList)); }
static int in_lang(int i) { return in_list(i) && (!selLang[0] || !wcscmp(chans[i].lang, selLang)); }
static void build_cats(void) {
    nCats = 0; nLangs = 0;
    for (int i = 0; i < nChans; i++) {
        if (!chans[i].group[0]) {
            if (chans[i].file == 0) wcscpy(chans[i].group, L"Mes cha\u00eenes");
            else { wcsncpy(chans[i].group, fileNames[chans[i].file], 95); wchar_t *d = wcsrchr(chans[i].group, L'.'); if (d) *d = 0; }
        }
        if (!in_list(i)) continue;
        int f = 0; for (int k = 0; k < nLangs; k++) if (!wcscmp(langs[k], chans[i].lang)) { f = 1; break; }
        if (!f && nLangs < 64) wcscpy(langs[nLangs++], chans[i].lang);
        if (!in_lang(i)) continue;
        f = 0; for (int k = 0; k < nCats; k++) if (!wcscmp(cats[k], chans[i].group)) { f = 1; break; }
        if (!f && nCats < 512) wcscpy(cats[nCats++], chans[i].group);
    }
    qsort(cats, nCats, sizeof cats[0], cat_cmp);
    qsort(langs, nLangs, sizeof langs[0], lang_cmp);
}
static void load_channels(void) { load_channels_raw(); if (migrate_playlists()) load_channels_raw(); build_cats(); }

#define GRP_MUSIC L"Musique"
static int wcs_has_ci(const wchar_t *h, const wchar_t *n) { size_t ln = wcslen(n); for (; *h; h++) { size_t k = 0; while (k < ln && h[k] && towlower(h[k]) == towlower(n[k])) k++; if (k == ln) return 1; } return 0; }
static int is_music(int i) { if (chans[i].file > 0 && chans[i].file < nFiles && !_wcsnicmp(fileNames[chans[i].file], L"musique", 7)) return 1;   /* playlist \u00ab Musique*.m3u \u00bb = webradios */
    if (chans[i].file != 0) return 0; if (!wcscmp(chans[i].group, GRP_MUSIC)) return 1; return (!chans[i].group[0] || !wcscmp(chans[i].group, L"Mes cha\u00eenes")) && wcs_has_ci(chans[i].name, L"radio"); }
static void save_own(int skip) {      /* reecrit mes_chaines.m3u (sans l'entree "skip") : ecriture atomique + copie de secours .bak */
    wchar_t full[MAX_PATH], tmp[MAX_PATH], bak[MAX_PATH];
    _snwprintf(full, MAX_PATH - 1, L"%s\\%s", iptvDir, MYFILE); full[MAX_PATH - 1] = 0;
    _snwprintf(tmp, MAX_PATH - 1, L"%s.tmp", full); tmp[MAX_PATH - 1] = 0;
    _snwprintf(bak, MAX_PATH - 1, L"%s.bak", full); bak[MAX_PATH - 1] = 0;
    HANDLE f = CreateFileW(tmp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, 0, NULL); int ok = f != INVALID_HANDLE_VALUE;
    if (ok) {
        DWORD w; ok = WriteFile(f, "#EXTM3U\r\n", 9, &w, NULL);
        for (int i = 0; ok && i < nChans; i++) {
            if (chans[i].file != 0 || i == skip) continue;
            char n[400], line[1600]; w8(chans[i].name, n, sizeof n);
            char g[200] = ""; if (chans[i].group[0] && wcscmp(chans[i].group, L"Mes cha\u00eenes")) { char g8[160]; w8(chans[i].group, g8, sizeof g8); snprintf(g, sizeof g, " group-title=\"%s\"", g8); }
            int l = snprintf(line, sizeof line, "#EXTINF:-1%s,%s\r\n%s\r\n", g, n, chans[i].url);
            ok = WriteFile(f, line, l, &w, NULL) && w == (DWORD)l;
        }
        if (ok) ok = FlushFileBuffers(f);
        CloseHandle(f);
    }
    if (ok) {
        if (GetFileAttributesW(full) != INVALID_FILE_ATTRIBUTES) CopyFileW(full, bak, FALSE);
        ok = MoveFileExW(tmp, full, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH);
    }
    if (!ok) { DeleteFileW(tmp); MessageBoxW(owner_w(), L"Impossible d'enregistrer la liste des cha\u00eenes (dossier iptv prot\u00e9g\u00e9 en \u00e9criture ?).", L"IPTV", MB_ICONERROR); }
}

static int is_playlist_url(const char *u) {
    if (strncmp(u, "http://", 7) && strncmp(u, "https://", 8)) return 0;
    char t[1100]; strncpy(t, u, 1099); t[1099] = 0;
    char *q = strpbrk(t, "?#"); if (q) *q = 0;
    size_t l = strlen(t); return l > 4 && !_stricmp(t + l - 4, ".m3u");
}

static void safe_name(const wchar_t *name, wchar_t *out) {
    int k = 0;
    for (const wchar_t *p = name; *p && k < 100; p++) out[k++] = wcschr(L"\\/:*?\"<>|", *p) ? L'_' : *p;
    while (k && (out[k - 1] == L' ' || out[k - 1] == L'.')) k--;
    if (!k) { wcscpy(out, L"playlist"); k = 8; }
    out[k] = 0; wcscat(out, L".m3u");
}

static int download_playlist(const wchar_t *url, const wchar_t *dest) {
    wchar_t tmp[MAX_PATH]; _snwprintf(tmp, MAX_PATH - 1, L"%s.tmp", dest); tmp[MAX_PATH - 1] = 0;
    DeleteUrlCacheEntryW(url);
    if (FAILED(URLDownloadToFileW(NULL, url, tmp, 0, NULL))) { DeleteFileW(tmp); return 0; }
    char head[4096] = ""; DWORD rd = 0;
    HANDLE f = CreateFileW(tmp, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL);
    if (f != INVALID_HANDLE_VALUE) { ReadFile(f, head, sizeof head - 1, &rd, NULL); head[rd] = 0; CloseHandle(f); }
    if (!strstr(head, "#EXTM3U") && !strstr(head, "#EXTINF")) { DeleteFileW(tmp); return 0; }
    return MoveFileExW(tmp, dest, MOVEFILE_REPLACE_EXISTING) != 0;
}

/* sources.txt : "fichier|url" pour pouvoir actualiser les playlists distantes */
static void sources_rewrite(const wchar_t *drop, const wchar_t *addFile, const wchar_t *addUrl) {
    wchar_t sp[MAX_PATH]; _snwprintf(sp, MAX_PATH - 1, L"%s\\sources.txt", iptvDir); sp[MAX_PATH - 1] = 0;
    char *old = read_all(sp); char dropU[300] = "", out[60000]; int o = 0; out[0] = 0;
    if (drop) { w8(drop, dropU, sizeof dropU); strcat(dropU, "|"); }
    if (addFile) { w8(addFile, dropU, sizeof dropU); strcat(dropU, "|"); }
    if (old) {
        char *p = old;
        while (*p) {
            char *e = strchr(p, '\n'); size_t len = e ? (size_t)(e - p) : strlen(p);
            char line[1300]; if (len > 1299) len = 1299; memcpy(line, p, len); line[len] = 0;
            while (len && (line[len - 1] == '\r')) line[--len] = 0;
            p = e ? e + 1 : p + strlen(p);
            if (!len || (dropU[0] && !strncmp(line, dropU, strlen(dropU)))) continue;
            if (o + (int)len + 3 < (int)sizeof out) o += snprintf(out + o, sizeof out - o, "%s\r\n", line);
        }
        free(old);
    }
    if (addFile && addUrl) { char f[300], u[1100]; w8(addFile, f, sizeof f); w8(addUrl, u, sizeof u); o += snprintf(out + o, sizeof out - o, "%s|%s\r\n", f, u); }
    HANDLE h = CreateFileW(sp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, 0, NULL);
    if (h != INVALID_HANDLE_VALUE) { DWORD w; WriteFile(h, out, o, &w, NULL); CloseHandle(h); }
}

static int refresh_sources(void) {
    wchar_t sp[MAX_PATH]; _snwprintf(sp, MAX_PATH - 1, L"%s\\sources.txt", iptvDir); sp[MAX_PATH - 1] = 0;
    char *t = read_all(sp); if (!t) return 0;
    int ok = 0; char *p = t;
    while (*p) {
        char *e = strchr(p, '\n'); size_t len = e ? (size_t)(e - p) : strlen(p);
        char line[1300]; if (len > 1299) len = 1299; memcpy(line, p, len); line[len] = 0;
        while (len && line[len - 1] == '\r') line[--len] = 0;
        p = e ? e + 1 : p + strlen(p);
        char *bar = strchr(line, '|'); if (!bar) continue; *bar = 0;
        wchar_t fw[300], uw[1100], dest[MAX_PATH]; u8w(line, fw, 300); u8w(bar + 1, uw, 1100);
        _snwprintf(dest, MAX_PATH - 1, L"%s\\%s", iptvDir, fw); dest[MAX_PATH - 1] = 0;
        if (download_playlist(uw, dest)) ok++;
    }
    free(t); return ok;
}

/* ajoute une playlist distante : telechargement + lecture des categories */
static void add_playlist(const wchar_t *name, const wchar_t *url) {
    wchar_t fn[160], dest[MAX_PATH]; safe_name(name, fn);
    _snwprintf(dest, MAX_PATH - 1, L"%s\\%s", iptvDir, fn); dest[MAX_PATH - 1] = 0;
    HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT));
    int ok = download_playlist(url, dest);
    SetCursor(old);
    if (!ok) { MessageBoxW(owner_w(), L"Téléchargement impossible (adresse invalide, ou ce n'est pas une playlist M3U).", L"IPTV", MB_ICONERROR); return; }
    sources_rewrite(NULL, fn, url);
}

/* anciennes "chaines" qui sont en fait des playlists .m3u distantes -> converties en playlist */
static int migrate_playlists(void) {
    static int tried = 0; if (tried) return 0; tried = 1;
    int changed = 0;
    for (int i = 0; i < nChans; i++) {
        if (chans[i].file != 0 || !is_playlist_url(chans[i].url)) continue;
        wchar_t u[1100], fn[160], dest[MAX_PATH]; u8w(chans[i].url, u, 1100); safe_name(chans[i].name, fn);
        _snwprintf(dest, MAX_PATH - 1, L"%s\\%s", iptvDir, fn); dest[MAX_PATH - 1] = 0;
        HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT));
        int ok = download_playlist(u, dest); SetCursor(old);
        if (ok) { sources_rewrite(NULL, fn, u); chans[i].file = -1; changed = 1; }
    }
    if (changed) save_own(-1);
    return changed;
}

static void play_channel(int i) {
    wchar_t u[1100]; u8w(chans[i].url, u, 1100);
    load_file(u);
    wcsncpy(chanTitle, chans[i].name, 255); chanTitle[255] = 0;
}

/* ----- petite fenêtre de saisie (nom + URL) ----- */
#define ID_NAME 101
#define ID_URL  102
static HWND hDlg, hEdName, hEdUrl;
static int dlgState;
static wchar_t dlgName[256], dlgUrl[1100];
static int dlgMusic, dlgShowMusic;
static int dlgCreds, dlgEyeOn; static wchar_t dlgUser[128], dlgPass[128], dlgPreUser[128], dlgPrePass[128]; static const wchar_t *dlgPassLbl, *dlgUserLbl;
static HWND hEdUser, hEdPass, hEdEye, hEdPwTarget;
static HBRUSH brDlg, brEdit;

static void draw_btn(const DRAWITEMSTRUCT *d, int accent) {
    wchar_t t[64]; GetWindowTextW(d->hwndItem, t, 64);
    int dis = (d->itemState & ODS_DISABLED) != 0; RECT r = d->rcItem;
    fill(d->hDC, &r, dis ? C_BAR : ((d->itemState & ODS_SELECTED) ? C_TROU : C_HOT));
    if (accent && !dis) frect(d->hDC, r.left, r.bottom - 2, r.right, r.bottom, C_ACC);
    text(d->hDC, t, &r, dis ? C_DIM : (accent ? C_ACC : C_FG), fUI, DT_CENTER);
}

static void draw_eye(const DRAWITEMSTRUCT *d, int on) {            /* icone oeil : barre = mot de passe masque */
    RECT r = d->rcItem; fill(d->hDC, &r, (d->itemState & ODS_SELECTED) ? C_TROU : C_HOT);
    int cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2; COLORREF col = on ? C_ACC : C_DIM;
    HPEN pn = CreatePen(PS_SOLID, S(2), col), op = (HPEN)SelectObject(d->hDC, pn); HBRUSH ob = (HBRUSH)SelectObject(d->hDC, GetStockObject(NULL_BRUSH));
    Ellipse(d->hDC, cx - S(10), cy - S(5), cx + S(10), cy + S(6));
    SelectObject(d->hDC, ob); SetDCBrushColor(d->hDC, col); SelectObject(d->hDC, GetStockObject(DC_BRUSH)); Ellipse(d->hDC, cx - S(3), cy - S(3), cx + S(4), cy + S(4));
    if (!on) { MoveToEx(d->hDC, cx - S(9), cy + S(8), NULL); LineTo(d->hDC, cx + S(10), cy - S(8)); }
    SelectObject(d->hDC, op); DeleteObject(pn);
}
static void draw_check(const DRAWITEMSTRUCT *d, int on) {
    RECT r = d->rcItem; fill(d->hDC, &r, C_BAR);
    int by = (r.top + r.bottom) / 2, bx = r.left + S(2);
    frect(d->hDC, bx, by - S(8), bx + S(16), by + S(8), on ? C_ACC : C_TROU);
    if (on) { HPEN pn = CreatePen(PS_SOLID, S(2), C_BG), op = SelectObject(d->hDC, pn); MoveToEx(d->hDC, bx + S(3), by, NULL); LineTo(d->hDC, bx + S(7), by + S(4)); LineTo(d->hDC, bx + S(13), by - S(4)); SelectObject(d->hDC, op); DeleteObject(pn); }
    RECT t = r; t.left = bx + S(26); text(d->hDC, dlgChkLbl ? dlgChkLbl : L"Cha\u00eene musicale / radio  (fond anim\u00e9 en vagues)", &t, C_FG, fUI, DT_LEFT);
}
static LRESULT CALLBACK DlgProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_CTLCOLOREDIT: SetTextColor((HDC)wp, C_FG); SetBkColor((HDC)wp, C_BG); return (LRESULT)brEdit;
    case WM_CTLCOLORSTATIC: SetTextColor((HDC)wp, C_DIM); SetBkMode((HDC)wp, TRANSPARENT); return (LRESULT)brDlg;
    case WM_DRAWITEM: if (((DRAWITEMSTRUCT *)lp)->CtlID == 91) draw_eye((DRAWITEMSTRUCT *)lp, dlgEyeOn); else if (((DRAWITEMSTRUCT *)lp)->CtlID == 90) draw_check((DRAWITEMSTRUCT *)lp, dlgMusic); else draw_btn((DRAWITEMSTRUCT *)lp, ((DRAWITEMSTRUCT *)lp)->CtlID == IDOK); return TRUE;
    case WM_COMMAND:
        if (LOWORD(wp) == 90) { dlgMusic = !dlgMusic; InvalidateRect((HWND)lp, NULL, TRUE); }
        else if (LOWORD(wp) == 91) { dlgEyeOn = !dlgEyeOn; if (hEdPwTarget) { SendMessage(hEdPwTarget, EM_SETPASSWORDCHAR, dlgEyeOn ? 0 : 0x25CF, 0); InvalidateRect(hEdPwTarget, NULL, TRUE); } InvalidateRect((HWND)lp, NULL, TRUE); if (hEdPwTarget) SetFocus(hEdPwTarget); }
        else if (LOWORD(wp) == IDOK) { GetWindowTextW(hEdName, dlgName, 256); if (hEdUrl) GetWindowTextW(hEdUrl, dlgUrl, 1100); if (hEdUser) GetWindowTextW(hEdUser, dlgUser, 128); if (hEdPass) GetWindowTextW(hEdPass, dlgPass, 128); dlgState = 1; }
        else if (LOWORD(wp) == IDCANCEL) dlgState = 2;
        return 0;
    case WM_CLOSE: dlgState = 2; return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

static int ask_entry(const wchar_t *ttl, const wchar_t *l1, const wchar_t *l2, const wchar_t *hint, const wchar_t *okt) {
    static int reg = 0;
    if (!reg) {
        brDlg = CreateSolidBrush(C_BAR); brEdit = CreateSolidBrush(C_BG);
        WNDCLASSW wc; memset(&wc, 0, sizeof wc);
        wc.lpfnWndProc = DlgProc; wc.hInstance = hInst; wc.lpszClassName = L"LavDlg";
        wc.hbrBackground = brDlg; wc.hCursor = LoadCursor(NULL, IDC_ARROW); wc.hIcon = LoadIconW(hInst, MAKEINTRESOURCEW(1));
        RegisterClassW(&wc); reg = 1;
    }
    HWND oh_ = dlgOwner ? dlgOwner : hMain;
    dlgState = 0; dlgName[0] = dlgUrl[0] = 0;
    hDlg = CreateWindowExW(WS_EX_DLGMODALFRAME, L"LavDlg", ttl ? ttl : L"Ajouter une chaîne IPTV", WS_POPUP | WS_CAPTION | WS_SYSMENU,
                           0, 0, 300, 200, oh_, NULL, hInst, NULL);
    int extra = dlgCreds ? S(72) : 0;
    int cw = S(520), ch = S(212) + extra;
    RECT wr, cr; GetWindowRect(hDlg, &wr); GetClientRect(hDlg, &cr);
    int ow = (wr.right - wr.left) - cr.right + cw, oh = (wr.bottom - wr.top) - cr.bottom + ch;
    RECT mr; GetWindowRect(oh_, &mr);
    SetWindowPos(hDlg, NULL, mr.left + ((mr.right - mr.left) - ow) / 2, mr.top + ((mr.bottom - mr.top) - oh) / 2, ow, oh, SWP_NOZORDER);
    BOOL dark = TRUE; HMODULE dwm = LoadLibraryW(L"dwmapi.dll");
    if (dwm) { HRESULT (WINAPI *f)(HWND, DWORD, LPCVOID, DWORD) = (void *)GetProcAddress(dwm, "DwmSetWindowAttribute");
               if (f) { f(hDlg, 20, &dark, sizeof dark); f(hDlg, 19, &dark, sizeof dark); } }
    HWND c;
    c = CreateWindowExW(0, L"STATIC", l1 ? l1 : L"Nom de la chaîne", WS_CHILD | WS_VISIBLE, S(16), S(12), S(480), S(18), hDlg, NULL, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1);
    hEdName = CreateWindowExW(0, L"EDIT", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | WS_BORDER | ES_AUTOHSCROLL | (dlgPwd == 2 ? ES_PASSWORD : 0), S(16), S(34), S(488), S(26), hDlg, (HMENU)ID_NAME, hInst, NULL); SendMessage(hEdName, WM_SETFONT, (WPARAM)fUI, 1);
    hEdUrl = NULL;
    if (dlgPwd != 2) {
    c = CreateWindowExW(0, L"STATIC", l2 ? l2 : L"Adresse du flux", WS_CHILD | WS_VISIBLE, S(16), S(72), S(488), S(18), hDlg, NULL, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1);
    hEdUrl = CreateWindowExW(0, L"EDIT", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | WS_BORDER | ES_AUTOHSCROLL | (dlgPwd ? ES_PASSWORD : 0), S(16), S(94), S(488), S(26), hDlg, (HMENU)ID_URL, hInst, NULL); SendMessage(hEdUrl, WM_SETFONT, (WPARAM)fUI, 1);
    }
    if (dlgShowMusic) CreateWindowExW(0, L"BUTTON", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(16), S(128), S(488), S(28), hDlg, (HMENU)90, hInst, NULL);
    else {
    c = CreateWindowExW(0, L"STATIC", hint ? hint : L"", WS_CHILD | WS_VISIBLE, S(16), S(132), S(488), S(18), hDlg, NULL, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fSmall, 1);
    }
    hEdUser = hEdPass = hEdPwTarget = NULL; dlgEyeOn = 0; dlgUser[0] = dlgPass[0] = 0;
    if (dlgCreds) {                                                   /* identifiants dans la meme fenetre : utilisateur + mot de passe + oeil */
        int y0 = S(158); int pwx = dlgCreds == 2 ? S(16) : S(258), pww = dlgCreds == 2 ? S(452) : S(212);
        if (dlgCreds == 1) {
            c = CreateWindowExW(0, L"STATIC", dlgUserLbl ? dlgUserLbl : L"Utilisateur  (facultatif)", WS_CHILD | WS_VISIBLE, S(16), y0, S(236), S(18), hDlg, NULL, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1);
            hEdUser = CreateWindowExW(0, L"EDIT", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | WS_BORDER | ES_AUTOHSCROLL, S(16), y0 + S(22), S(230), S(26), hDlg, NULL, hInst, NULL); SendMessage(hEdUser, WM_SETFONT, (WPARAM)fUI, 1);
        }
        c = CreateWindowExW(0, L"STATIC", dlgPassLbl ? dlgPassLbl : L"Mot de passe  (facultatif)", WS_CHILD | WS_VISIBLE, pwx, y0, S(250), S(18), hDlg, NULL, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1);
        hEdPass = CreateWindowExW(0, L"EDIT", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | WS_BORDER | ES_AUTOHSCROLL | ES_PASSWORD, pwx, y0 + S(22), pww, S(26), hDlg, NULL, hInst, NULL); SendMessage(hEdPass, WM_SETFONT, (WPARAM)fUI, 1);
        hEdEye = CreateWindowExW(0, L"BUTTON", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(474), y0 + S(22), S(30), S(26), hDlg, (HMENU)91, hInst, NULL);
        hEdPwTarget = hEdPass; SetWindowTextW(hEdUser ? hEdUser : hEdPass, hEdUser ? dlgPreUser : dlgPrePass); if (hEdUser) SetWindowTextW(hEdPass, dlgPrePass);
    } else if (dlgPwd == 1 && hEdUrl) {                               /* invites d'authentification : oeil a cote du champ mot de passe */
        MoveWindow(hEdUrl, S(16), S(94), S(454), S(26), TRUE); hEdPwTarget = hEdUrl;
        hEdEye = CreateWindowExW(0, L"BUTTON", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(474), S(94), S(30), S(26), hDlg, (HMENU)91, hInst, NULL);
    } else if (dlgPwd == 2) {
        MoveWindow(hEdName, S(16), S(34), S(454), S(26), TRUE); hEdPwTarget = hEdName;
        hEdEye = CreateWindowExW(0, L"BUTTON", L"", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(474), S(34), S(30), S(26), hDlg, (HMENU)91, hInst, NULL);
    }
    c = CreateWindowExW(0, L"BUTTON", okt, WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(298), S(166) + extra, S(100), S(30), hDlg, (HMENU)IDOK, hInst, NULL);
    c = CreateWindowExW(0, L"BUTTON", L"Annuler", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(404), S(166) + extra, S(100), S(30), hDlg, (HMENU)IDCANCEL, hInst, NULL);
    SendMessage(hDlg, DM_SETDEFID, IDOK, 0);
    if (dlgPreName[0]) SetWindowTextW(hEdName, dlgPreName);
    if (dlgPreUrl[0] && hEdUrl) SetWindowTextW(hEdUrl, dlgPreUrl);
    if (dlgNameRO) SendMessage(hEdName, EM_SETREADONLY, TRUE, 0);
    int prevMenu = menuOpen; menuOpen = 1; EnableWindow(oh_, FALSE);
    ShowWindow(hDlg, SW_SHOW); SetForegroundWindow(hDlg); SetFocus(hEdName);
    MSG msg;
    while (dlgState == 0) {
        int r = GetMessage(&msg, NULL, 0, 0);
        if (r <= 0) { if (r == 0) PostQuitMessage((int)msg.wParam); dlgState = 2; break; }
        if (!IsDialogMessage(hDlg, &msg)) { TranslateMessage(&msg); DispatchMessage(&msg); }
    }
    EnableWindow(oh_, TRUE); DestroyWindow(hDlg); hDlg = NULL; menuOpen = prevMenu;
    SetForegroundWindow(oh_);
    SecureZeroMemory(dlgPrePass, sizeof dlgPrePass); dlgPreName[0] = dlgPreUrl[0] = dlgPreUser[0] = 0; dlgNameRO = 0; dlgShowMusic = 0; dlgPwd = 0; dlgChkLbl = NULL; dlgCreds = 0; dlgPassLbl = dlgUserLbl = NULL; hEdUser = hEdPass = hEdPwTarget = NULL;
    return dlgState == 1;
}

static int ask_channel(void) {
    dlgShowMusic = 1; dlgMusic = 0;
    return ask_entry(L"Ajouter une cha\u00eene IPTV", L"Nom de la cha\u00eene",
                     L"Adresse du flux  (http, https, rtmp, rtsp, udp, m3u8\u2026)",
                     L"Enregistr\u00e9e dans le dossier iptv, puis lue imm\u00e9diatement.", L"Ajouter");
}
static int ask_playlist(void) {
    return ask_entry(L"Ajouter une playlist IPTV", L"Nom de la playlist",
                     L"Adresse de la playlist  (.m3u ou .m3u8, ex. https://iptv-org.github.io/iptv/index.m3u)",
                     L"T\u00e9l\u00e9charg\u00e9e dans le dossier iptv : cat\u00e9gories et cha\u00eenes lues automatiquement.", L"Ajouter");
}

static void esc_amp(const wchar_t *src, wchar_t *dst, int cap) {
    int k = 0;
    for (const wchar_t *p = src; *p && k < cap - 3 && (p - src) < 90; p++) { dst[k++] = *p; if (*p == L'&') dst[k++] = L'&'; }
    dst[k] = 0;
}

static int run_menu(HMENU m, RECT anchor) {
    HWND ph = cur_panel(); POINT p = { anchor.left, anchor.top }; ClientToScreen(ph, &p);
    menuOpen = 1;
    int c = TrackPopupMenu(m, TPM_BOTTOMALIGN | TPM_LEFTALIGN | TPM_RETURNCMD, p.x, p.y - S(2), 0, ph, NULL);
    menuOpen = 0; DestroyMenu(m); SetFocus(hMain);
    return c;
}
static void add_item(HMENU m, int i, const char *cur) {
    wchar_t t[256]; esc_amp(chans[i].name, t, 256);
    AppendMenuW(m, MF_STRING | (cur && !strcmp(cur, chans[i].url) ? MF_CHECKED : 0), 5000 + i, t);
}

static void iptv_exec(int c) {
    if (c >= 5000 && c < 5000 + nChans) play_channel(c - 5000);
    else if (c == 4000) {
        if (ask_channel()) {
            wchar_t *u = dlgUrl; while (*u == L' ') u++;
            char u8[1100]; w8(u, u8, sizeof u8);
            if (*u && is_playlist_url(u8)) {           /* .m3u distant : c'est une playlist, pas un flux */
                if (!dlgName[0]) wcsncpy(dlgName, L"playlist", 120);
                add_playlist(dlgName, u); load_channels(); selCat[0] = 0; inval(); return;
            }
            if (*u) {
                if (!dlgName[0]) wcsncpy(dlgName, u, 120);
                load_channels();
                if (!ensure_cap()) return;
                Chan *n = &chans[nChans]; memset(n, 0, sizeof *n);
                wcsncpy(n->name, dlgName, 127); w8(u, n->url, 1024); n->file = 0; if (dlgMusic) wcscpy(n->group, GRP_MUSIC);
                nChans++; save_own(-1); load_channels();
                for (int i = nChans - 1; i >= 0; i--) if (chans[i].file == 0) { play_channel(i); break; }
            }
        }
    }
    else if (c == 4003) {
        if (ask_playlist()) {
            wchar_t *u = dlgUrl; while (*u == L' ') u++;
            if (*u) {
                if (!dlgName[0]) wcsncpy(dlgName, L"playlist", 120);
                add_playlist(dlgName, u); load_channels(); selCat[0] = 0;
                wchar_t fn[160]; safe_name(dlgName, fn); int n = 0, k = 0; wchar_t seen[64][96];
                for (int i = 0; i < nChans; i++) if (chans[i].file > 0 && !_wcsicmp(fileNames[chans[i].file], fn)) {
                    n++; int f = 0; for (int j = 0; j < k; j++) if (!wcscmp(seen[j], chans[i].group)) { f = 1; break; }
                    if (!f && k < 64) wcscpy(seen[k++], chans[i].group);
                }
                wchar_t msg[260]; _snwprintf(msg, 259, L"Playlist ajout\u00e9e : %d cha\u00eene(s).\nUtilisez les s\u00e9lecteurs Cat\u00e9gorie puis Cha\u00eene.", n); msg[259] = 0;
                if (n) MessageBoxW(owner_w(), msg, L"IPTV", MB_ICONINFORMATION);
            }
        }
    }
    else if (c == 4004) {
        HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); int ok = refresh_sources(); SetCursor(old);
        load_channels();
        wchar_t msg[100]; _snwprintf(msg, 99, L"%d playlist(s) actualis\u00e9e(s).", ok); msg[99] = 0; MessageBoxW(owner_w(), msg, L"IPTV", MB_ICONINFORMATION);
    }
    else if (c >= 20000 && c < 20064) {
        int f = c - 20000; wchar_t q[300]; _snwprintf(q, 299, L"Supprimer la playlist \u00ab %s \u00bb ?", fileNames[f]); q[299] = 0;
        if (f < nFiles && MessageBoxW(owner_w(), q, L"IPTV", MB_YESNO | MB_ICONQUESTION) == IDYES) {
            wchar_t p[MAX_PATH]; _snwprintf(p, MAX_PATH - 1, L"%s\%s", iptvDir, fileNames[f]); p[MAX_PATH - 1] = 0;
            DeleteFileW(p); sources_rewrite(fileNames[f], NULL, NULL); selCat[0] = 0; selLang[0] = 0; selList[0] = 0; save_sel(); load_channels();
        }
    }
    else if (c == 4001) {
        wchar_t buf[MAX_PATH] = L""; OPENFILENAMEW o; memset(&o, 0, sizeof o);
        o.lStructSize = sizeof o; o.hwndOwner = hMain; o.lpstrFile = buf; o.nMaxFile = MAX_PATH;
        o.lpstrFilter = L"Playlists\0*.m3u;*.m3u8;*.txt\0Tous les fichiers\0*.*\0";
        o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_EXPLORER;
        if (GetOpenFileNameW(&o)) {
            wchar_t *b = wcsrchr(buf, L'\\'); b = b ? b + 1 : buf;
            wchar_t dst[MAX_PATH]; _snwprintf(dst, MAX_PATH - 1, L"%s\\%s", iptvDir, b); dst[MAX_PATH - 1] = 0;
            if (CopyFileW(buf, dst, FALSE)) {
                load_channels(); int n = 0;
                for (int i = 0; i < nChans; i++) if (chans[i].file > 0 && !_wcsicmp(fileNames[chans[i].file], b)) n++;
                wchar_t msg[200]; _snwprintf(msg, 199, L"Playlist importée : %d chaîne(s).\nUtilisez les sélecteurs Catégorie / Chaîne.", n); msg[199] = 0;
                MessageBoxW(owner_w(), msg, L"IPTV", MB_ICONINFORMATION);
            } else MessageBoxW(owner_w(), L"Import impossible.", L"IPTV", MB_ICONERROR);
        }
    }
    else if (c == 4002) ShellExecuteW(NULL, L"open", iptvDir, NULL, NULL, SW_SHOWNORMAL);
    else if (c >= 9000 && c < 9000 + nChans) {
        wchar_t q[300]; _snwprintf(q, 299, L"Supprimer « %s » ?", chans[c - 9000].name); q[299] = 0;
        if (MessageBoxW(owner_w(), q, L"IPTV", MB_YESNO | MB_ICONQUESTION) == IDYES) { save_own(c - 9000); load_channels(); }
    }
    inval();
}

/* ================= RESEAUX : dossiers locaux, partages Windows (SMB), FTP, WebDAV ================= */
typedef struct { wchar_t name[96]; int video; wchar_t url[1100]; wchar_t user[128]; wchar_t pass[128]; int insecure; int grp; } NetSrc;   /* grp : 0 = onglet Dossiers, 1 = onglet Reseaux */
static NetSrc nets[64]; static int nNets;
static int netSrc = -1; static wchar_t netRoot[1100], netLoc[1100], netListed[1100];
typedef struct { wchar_t name[260]; int dir; char h[16]; } NEnt;
static NEnt *nEnts; static int nEnt, capEnt;
static int netGrp = 1;                                                 /* groupe affiche par le bouton IPTV : 0 Dossiers, 1 Reseaux */
/* ================= MEGA : coeur portable (liens publics dossier / fichier, avec ou sans mot de passe) ================= */
typedef struct { char h[16], p[16]; int dir; char name[300]; long long size; BYTE key[32]; int klen; } MNode;
typedef struct { char root[16]; char top[16]; int isFile; int ok; MNode *n; int cnt, cap; } MTree;
typedef struct { int type; char handle[16]; BYTE key[32]; int klen; int needPass; BYTE pdata[128]; int pdlen; } MLink;
/* primitives fournies par le systeme (bcrypt sous Windows, OpenSSL pour les tests) */
static int mg_aes_ecb(const BYTE *key16, const BYTE *in, BYTE *out, int len, int enc);
static int mg_aes_cbc_dec0(const BYTE *key16, const BYTE *in, BYTE *out, int len);
static int mg_pbkdf2_sha512(const BYTE *pw, int pwl, const BYTE *salt, int sl, int iter, BYTE *out, int ol);
static int mg_hmac_sha256(const BYTE *key, int kl, const BYTE *data, int dl, BYTE *out32);

static int mg_b64d(const char *s, BYTE *out, int cap) {                    /* base64 url-safe ou standard, sans "=" obligatoire */
    int k = 0; unsigned acc = 0; int bits = 0;
    for (; *s; s++) {
        int v; char c = *s;
        if (c >= 'A' && c <= 'Z') v = c - 'A'; else if (c >= 'a' && c <= 'z') v = c - 'a' + 26; else if (c >= '0' && c <= '9') v = c - '0' + 52;
        else if (c == '-' || c == '+') v = 62; else if (c == '_' || c == '/') v = 63; else if (c == '=' || c == ',' ) continue; else return -1;
        acc = (acc << 6) | (unsigned)v; bits += 6;
        if (bits >= 8) { bits -= 8; if (k >= cap) return -1; out[k++] = (BYTE)(acc >> bits); acc &= (1u << bits) - 1; }
    }
    return k;
}
static void mg_b64e(const BYTE *in, int n, char *o) {
    static const char T[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"; int k = 0;
    for (int i = 0; i < n; i += 3) {
        unsigned v = (unsigned)in[i] << 16 | (i + 1 < n ? (unsigned)in[i + 1] << 8 : 0) | (i + 2 < n ? in[i + 2] : 0);
        o[k++] = T[v >> 18 & 63]; o[k++] = T[v >> 12 & 63]; if (i + 1 < n) o[k++] = T[v >> 6 & 63]; if (i + 2 < n) o[k++] = T[v & 63];
    }
    o[k] = 0;
}
/* ---- extraction JSON minimale (objets plats) ---- */
static int mg_utf8_put(char *o, int *k, int cap, unsigned cp) {
    if (cp < 0x80) { if (*k + 1 >= cap) return 0; o[(*k)++] = (char)cp; }
    else if (cp < 0x800) { if (*k + 2 >= cap) return 0; o[(*k)++] = (char)(0xC0 | cp >> 6); o[(*k)++] = (char)(0x80 | (cp & 63)); }
    else if (cp < 0x10000) { if (*k + 3 >= cap) return 0; o[(*k)++] = (char)(0xE0 | cp >> 12); o[(*k)++] = (char)(0x80 | (cp >> 6 & 63)); o[(*k)++] = (char)(0x80 | (cp & 63)); }
    else { if (*k + 4 >= cap) return 0; o[(*k)++] = (char)(0xF0 | cp >> 18); o[(*k)++] = (char)(0x80 | (cp >> 12 & 63)); o[(*k)++] = (char)(0x80 | (cp >> 6 & 63)); o[(*k)++] = (char)(0x80 | (cp & 63)); }
    return 1;
}
static int mg_jstr(const char *s, char *out, int cap) {                    /* lit une chaine JSON apres le guillemet ouvrant ; retourne 1 si fermee */
    int k = 0;
    for (; *s && *s != '"'; s++) {
        if (*s == '\\' && s[1]) {
            s++;
            if (*s == 'u' && s[1] && s[2] && s[3] && s[4]) {
                char h[5] = { s[1], s[2], s[3], s[4], 0 }; unsigned cp = (unsigned)strtoul(h, NULL, 16); s += 4;
                if (cp >= 0xD800 && cp < 0xDC00 && s[1] == '\\' && s[2] == 'u') { char h2[5] = { s[3], s[4], s[5], s[6], 0 }; unsigned lo = (unsigned)strtoul(h2, NULL, 16); if (lo >= 0xDC00 && lo < 0xE000) { cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00); s += 6; } }
                mg_utf8_put(out, &k, cap, cp);
            } else { char c = *s == 'n' ? '\n' : *s == 't' ? '\t' : *s == 'r' ? '\r' : *s; if (k + 1 < cap) out[k++] = c; }
        } else if (k + 1 < cap) out[k++] = *s;
    }
    out[k] = 0; return *s == '"';
}
static int mg_jget(const char *obj, const char *key, char *out, int cap) {  /* "key":"valeur" ou "key":nombre (espaces tolérés) */
    char pat[48]; snprintf(pat, sizeof pat, "\"%s\"", key); size_t pl = strlen(pat); const char *p = obj;
    while ((p = strstr(p, pat)) != NULL) {
        const char *q = p - 1; while (q >= obj && (*q == ' ' || *q == '\n' || *q == '\r')) q--;
        const char *v = p + pl; while (*v == ' ') v++;
        if ((q < obj || *q == '{' || *q == ',') && *v == ':') {
            v++; while (*v == ' ') v++;
            if (*v == '"') return mg_jstr(v + 1, out, cap);
            int k = 0; while (*v && *v != ',' && *v != '}' && *v != ']' && *v != ' ' && k < cap - 1) out[k++] = *v++; out[k] = 0; return k > 0;
        }
        p += pl;
    }
    out[0] = 0; return 0;
}
/* ---- liens ---- */
static int mg_is_link(const char *u) { return strstr(u, "mega.nz") || strstr(u, "mega.io") || strstr(u, "mega.co.nz"); }
static int mg_parse_link(const char *url, MLink *L) {
    memset(L, 0, sizeof *L); const char *p;
    if ((p = strstr(url, "#P!")) != NULL) {                                   /* lien protege par mot de passe */
        char tmp[300]; int k = 0; p += 3; while (*p && *p != '/' && *p != '?' && *p != ' ' && k < 299) tmp[k++] = *p++; tmp[k] = 0;
        L->pdlen = mg_b64d(tmp, L->pdata, sizeof L->pdata); if (L->pdlen < 88) return 0; L->needPass = 1; return 1;
    }
    const char *key = NULL, *h = NULL; int type = -1;
    if ((p = strstr(url, "/folder/")) != NULL) { type = 0; h = p + 8; key = strchr(h, '#'); }
    else if ((p = strstr(url, "/file/")) != NULL) { type = 1; h = p + 6; key = strchr(h, '#'); }
    else if ((p = strstr(url, "#F!")) != NULL) { type = 0; h = p + 3; key = strchr(h, '!'); }
    else if ((p = strstr(url, "#!")) != NULL) { type = 1; h = p + 2; key = strchr(h, '!'); }
    if (type < 0 || !h || !key) return 0;
    int hl = (int)(key - h); if (hl < 4 || hl > 12) return 0; memcpy(L->handle, h, (size_t)hl); L->handle[hl] = 0; key++;
    char kb[100]; int k = 0; while (*key && *key != '/' && *key != '?' && *key != ' ' && *key != '#' && k < 99) kb[k++] = *key++; kb[k] = 0;
    L->type = type; L->klen = mg_b64d(kb, L->key, 32);
    if (L->klen != (type == 0 ? 16 : 32)) return 0;
    return 1;
}
/* mot de passe : -1 mot de passe faux, 0 lien illisible, 1 ok */
static int mg_unlock(MLink *L, const char *pw) {
    const BYTE *d = L->pdata; int type = d[1]; if (type != 0 && type != 1) return 0;
    int kl = type == 0 ? 16 : 32; if (L->pdlen != 8 + 32 + kl + 32) return 0;
    BYTE dk[64], mac[32];
    if (!mg_pbkdf2_sha512((const BYTE *)pw, (int)strlen(pw), d + 8, 32, 100000, dk, 64)) return 0;
    if (!mg_hmac_sha256(dk + 32, 32, d, 8 + 32 + kl, mac)) return 0;
    if (memcmp(mac, d + 8 + 32 + kl, 32)) return -1;
    L->type = type; mg_b64e(d + 2, 6, L->handle); L->klen = kl;
    for (int i = 0; i < kl; i++) L->key[i] = d[40 + i] ^ dk[i];
    L->needPass = 0; return 1;
}
/* ---- noeuds ---- */
static void mg_node_key16(const BYTE *raw, int klen, BYTE *k16) {
    if (klen >= 32) for (int i = 0; i < 16; i++) k16[i] = raw[i] ^ raw[16 + i]; else memcpy(k16, raw, 16);
}
static int mg_attr_name(const BYTE *raw, int klen, const char *a, char *name, int cap) {     /* 1 si "MEGA{...}" lu */
    BYTE k16[16], buf[1200], dec[1200]; mg_node_key16(raw, klen, k16);
    int n = mg_b64d(a, buf, sizeof buf); if (n < 16) return 0; n &= ~15;
    if (!mg_aes_cbc_dec0(k16, buf, dec, n)) return 0;
    dec[n < (int)sizeof dec ? n : (int)sizeof dec - 1] = 0;
    if (memcmp(dec, "MEGA{", 5)) return 0;
    if (!mg_jget((const char *)dec + 4, "n", name, cap)) name[0] = 0;
    return 1;
}
static MNode *mg_add(MTree *t) {
    if (t->cnt >= t->cap) { int nc = t->cap ? t->cap * 2 : 256; MNode *p = (MNode *)realloc(t->n, (size_t)nc * sizeof(MNode)); if (!p) return NULL; t->n = p; t->cap = nc; }
    MNode *n = &t->n[t->cnt++]; memset(n, 0, sizeof *n); return n;
}
/* "f" : liste plate des noeuds d'un dossier partage. Retourne 1 si la cle du dossier a bien decrypte la racine. */
static int mgDiagTot, mgDiagK, mgDiagOk; static char mgDiagTxt[700];                              /* diagnostic : noeuds recus / cles lues / noms dechiffres */
static int mg_parse_f(const char *json, const BYTE *master16, MTree *t) {
    const char *p = strstr(json, "\"f\""); mgDiagTot = mgDiagK = mgDiagOk = 0; mgDiagTxt[0] = 0; if (!p) { snprintf(mgDiagTxt, sizeof mgDiagTxt, "pas de liste f : %.120s", json); return 0; } p = strchr(p, '['); if (!p) return 0; p++; int rootOk = 0;
    while ((p = strchr(p, '{')) != NULL) {
        const char *e = strchr(p, '}'); if (!e) break;
        size_t ol = (size_t)(e - p) + 1; char *obj = (char *)malloc(ol + 1); if (!obj) break; memcpy(obj, p, ol); obj[ol] = 0; p = e + 1;
        char h[32], par[32], ty[16], a[1500], k[600], sz[32];
        mg_jget(obj, "h", h, sizeof h); mg_jget(obj, "p", par, sizeof par); mg_jget(obj, "t", ty, sizeof ty); mg_jget(obj, "a", a, sizeof a); mg_jget(obj, "k", k, sizeof k); mg_jget(obj, "s", sz, sizeof sz);
        int type = atoi(ty); free(obj);
        if (!h[0] || (type != 0 && type != 1)) continue;
        if (mgDiagTot < 4) { size_t dl = strlen(mgDiagTxt); snprintf(mgDiagTxt + dl, sizeof mgDiagTxt - dl, "\n#%d t=%d p=%s k=%.40s a=%d", mgDiagTot, type, par[0] ? "oui" : "-", k, (int)strlen(a)); }
        mgDiagTot++;
        BYTE raw[64]; int el = 0, ok = 0, gotk = 0;
        const char *seg = k;                                             /* k peut contenir plusieurs cles : "h1:cle1/h2:cle2" */
        while (seg && *seg && !ok) {
            const char *nx = strchr(seg, '/'); const char *kp = strchr(seg, ':'); if (kp && (!nx || kp < nx)) {
                char kb[200]; int kl = 0; kp++; while (*kp && *kp != '/' && kl < 199) kb[kl++] = *kp++; kb[kl] = 0;
                BYTE enc[64]; int n = mg_b64d(kb, enc, sizeof enc);
                if ((n == 16 || n == 32) && mg_aes_ecb(master16, enc, raw, n, 0)) { gotk = 1; el = n; ok = mg_attr_name(raw, el, a, (char[300]){0}, 300); }
            }
            seg = nx ? nx + 1 : NULL;
        }
        if (!ok && type == 1) { memcpy(raw, master16, 16); el = 16; gotk = 1; ok = mg_attr_name(raw, el, a, (char[300]){0}, 300); }   /* la racine : la cle du lien EST la cle du dossier */
        if (gotk) mgDiagK++;
        if (!gotk) continue;
        MNode *n = mg_add(t); if (!n) break;
        strncpy(n->h, h, 15); strncpy(n->p, par, 15); n->dir = type == 1; n->size = atoll(sz); memcpy(n->key, raw, (size_t)el); n->klen = el;
        if (ok) { mg_attr_name(raw, el, a, n->name, sizeof n->name); mgDiagOk++; } else strcpy(n->name, "(nom illisible)");
        if (mgDiagTot <= 4) { size_t dl = strlen(mgDiagTxt); snprintf(mgDiagTxt + dl, sizeof mgDiagTxt - dl, " -> %s(kl=%d)", ok ? "OK" : "nom illisible", el); }
        if (!strcmp(h, t->root) && ok) rootOk = 1;
    }
    t->top[0] = 0;                                                       /* noeud de tete : le seul dont le parent n'est pas dans la liste (son h differe du handle du lien) */
    for (int i = 0; i < t->cnt && !t->top[0]; i++) { int found = 0; for (int j = 0; j < t->cnt; j++) if (j != i && !strcmp(t->n[j].h, t->n[i].p)) { found = 1; break; } if (!found && t->n[i].dir) strncpy(t->top, t->n[i].h, 15); }
    if (!t->top[0]) strncpy(t->top, t->root, 15);
    return rootOk || mgDiagOk > 0;
}
static MNode *mg_find(MTree *t, const char *h) { for (int i = 0; i < t->cnt; i++) if (!strcmp(t->n[i].h, h)) return &t->n[i]; return NULL; }
static void mg_free(MTree *t) { free(t->n); memset(t, 0, sizeof *t); }
/* ---- flux : AES-128-CTR (MEGA) : nonce 8 octets + compteur 64 bits big-endian = indice du bloc ---- */
static void mg_file_iv(const BYTE *raw32, BYTE *key16, BYTE *nonce8) { mg_node_key16(raw32, 32, key16); memcpy(nonce8, raw32 + 16, 8); }
static int mg_ctr_xor(const BYTE *key16, const BYTE *nonce8, long long pos, BYTE *buf, int n) {
    long long b0 = pos >> 4; int off = (int)(pos & 15); int nb = (off + n + 15) / 16;
    BYTE *ctr = (BYTE *)malloc((size_t)nb * 16 * 2); if (!ctr) return 0; BYTE *ks = ctr + (size_t)nb * 16;
    for (int i = 0; i < nb; i++) { memcpy(ctr + i * 16, nonce8, 8); unsigned long long c = (unsigned long long)(b0 + i); for (int j = 0; j < 8; j++) ctr[i * 16 + 8 + j] = (BYTE)(c >> (56 - 8 * j)); }
    if (!mg_aes_ecb(key16, ctr, ks, nb * 16, 1)) { free(ctr); return 0; }
    for (int i = 0; i < n; i++) buf[i] ^= ks[off + i];
    free(ctr); return 1;
}

/* ---- primitives Windows (bcrypt) ---- */
static BCRYPT_ALG_HANDLE hAesEcb, hAesCbc;
static int mg_crypto_init(void) {
    if (hAesEcb && hAesCbc) return 1;
    if (BCryptOpenAlgorithmProvider(&hAesEcb, BCRYPT_AES_ALGORITHM, NULL, 0) < 0) return 0;
    BCryptSetProperty(hAesEcb, BCRYPT_CHAINING_MODE, (PUCHAR)BCRYPT_CHAIN_MODE_ECB, sizeof(BCRYPT_CHAIN_MODE_ECB), 0);
    if (BCryptOpenAlgorithmProvider(&hAesCbc, BCRYPT_AES_ALGORITHM, NULL, 0) < 0) return 0;
    BCryptSetProperty(hAesCbc, BCRYPT_CHAINING_MODE, (PUCHAR)BCRYPT_CHAIN_MODE_CBC, sizeof(BCRYPT_CHAIN_MODE_CBC), 0);
    return 1;
}
static int mg_aes_ecb(const BYTE *key16, const BYTE *in, BYTE *out, int len, int enc) {
    if (!mg_crypto_init()) return 0;
    BCRYPT_KEY_HANDLE k; if (BCryptGenerateSymmetricKey(hAesEcb, &k, NULL, 0, (PUCHAR)key16, 16, 0) < 0) return 0;
    ULONG r = 0; NTSTATUS st = enc ? BCryptEncrypt(k, (PUCHAR)in, len, NULL, NULL, 0, out, len, &r, 0) : BCryptDecrypt(k, (PUCHAR)in, len, NULL, NULL, 0, out, len, &r, 0);
    BCryptDestroyKey(k); return st >= 0;
}
static int mg_aes_cbc_dec0(const BYTE *key16, const BYTE *in, BYTE *out, int len) {
    if (!mg_crypto_init()) return 0;
    BCRYPT_KEY_HANDLE k; if (BCryptGenerateSymmetricKey(hAesCbc, &k, NULL, 0, (PUCHAR)key16, 16, 0) < 0) return 0;
    BYTE iv[16]; memset(iv, 0, 16); ULONG r = 0; NTSTATUS st = BCryptDecrypt(k, (PUCHAR)in, len, NULL, iv, 16, out, len, &r, 0);
    BCryptDestroyKey(k); return st >= 0;
}
static int mg_hmac_generic(LPCWSTR alg, const BYTE *key, int kl, const BYTE *data, int dl, BYTE *out, int ol) {
    BCRYPT_ALG_HANDLE h; if (BCryptOpenAlgorithmProvider(&h, alg, NULL, BCRYPT_ALG_HANDLE_HMAC_FLAG) < 0) return 0;
    BCRYPT_HASH_HANDLE hh; int ok = 0;
    if (BCryptCreateHash(h, &hh, NULL, 0, (PUCHAR)key, (ULONG)kl, 0) >= 0) { ok = BCryptHashData(hh, (PUCHAR)data, (ULONG)dl, 0) >= 0 && BCryptFinishHash(hh, out, (ULONG)ol, 0) >= 0; BCryptDestroyHash(hh); }
    BCryptCloseAlgorithmProvider(h, 0); return ok;
}
static int mg_hmac_sha256(const BYTE *key, int kl, const BYTE *data, int dl, BYTE *out32) { return mg_hmac_generic(BCRYPT_SHA256_ALGORITHM, key, kl, data, dl, out32, 32); }
static int mg_pbkdf2_sha512(const BYTE *pw, int pwl, const BYTE *salt, int sl, int iter, BYTE *out, int ol) {
    BCRYPT_ALG_HANDLE h; if (BCryptOpenAlgorithmProvider(&h, BCRYPT_SHA512_ALGORITHM, NULL, BCRYPT_ALG_HANDLE_HMAC_FLAG) < 0) return 0;
    NTSTATUS st = BCryptDeriveKeyPBKDF2(h, (PUCHAR)pw, (ULONG)pwl, (PUCHAR)salt, (ULONG)sl, (ULONGLONG)iter, out, (ULONG)ol, 0);
    BCryptCloseAlgorithmProvider(h, 0); return st >= 0;
}

static void exe_dir(wchar_t *d);
static void net_src_menu(void), net_browse(void), net_media_menu(void);
static HWND net_owner(void) { return hMgr ? hMgr : hMain; }

/* ----- mots de passe : chiffres avec DPAPI (lies a la session Windows de l'utilisateur) ----- */
static void net_pw_enc(const wchar_t *pw, char *hex, int cap) {
    hex[0] = 0; if (!pw[0]) return;
    char u[400]; w8(pw, u, sizeof u); DATA_BLOB in, out; in.cbData = (DWORD)strlen(u); in.pbData = (BYTE *)u;
    if (CryptProtectData(&in, L"Lecteur A/V", NULL, NULL, NULL, 0, &out)) {
        if ((int)out.cbData * 2 + 1 <= cap) for (DWORD i = 0; i < out.cbData; i++) sprintf(hex + i * 2, "%02x", out.pbData[i]);
        LocalFree(out.pbData);
    }
}
static void net_pw_dec(const char *hex, wchar_t *pw, int cap) {
    pw[0] = 0; size_t n = strlen(hex) / 2; if (!n) return;
    BYTE *b = (BYTE *)malloc(n); if (!b) return;
    for (size_t i = 0; i < n; i++) { unsigned v = 0; sscanf(hex + i * 2, "%2x", &v); b[i] = (BYTE)v; }
    DATA_BLOB in, out; in.cbData = (DWORD)n; in.pbData = b;
    if (CryptUnprotectData(&in, NULL, NULL, NULL, NULL, 0, &out)) {
        char u[400]; DWORD l = out.cbData < 399 ? out.cbData : 399; memcpy(u, out.pbData, l); u[l] = 0; u8w(u, pw, cap);
        SecureZeroMemory(out.pbData, out.cbData); LocalFree(out.pbData);
    }
    free(b);
}

/* ----- adresses ----- */
static int net_kind(const wchar_t *u) {                               /* 0 = dossier local / partage Windows, 1 = FTP, 2 = WebDAV (http/https), 3 = MEGA */
    if (!_wcsnicmp(u, L"mega:", 5)) return 3;
    if ((!_wcsnicmp(u, L"http://", 7) || !_wcsnicmp(u, L"https://", 8)) && (wcsstr(u, L"mega.nz") || wcsstr(u, L"mega.io") || wcsstr(u, L"mega.co.nz"))) { const wchar_t *d = wcsstr(u, L"://") + 3; if (!_wcsnicmp(d, L"mega.", 5) || !_wcsnicmp(d, L"www.mega.", 9)) return 3; }
    if (!_wcsnicmp(u, L"ftp://", 6)) return 1;
    if (!_wcsnicmp(u, L"http://", 7) || !_wcsnicmp(u, L"https://", 8)) return 2;
    return 0;
}
static int net_is_unc(const wchar_t *u) { return u[0] == L'\\' && u[1] == L'\\'; }
static void pct_enc(const wchar_t *s, wchar_t *o, int cap) {
    char u[1500]; w8(s, u, sizeof u); int k = 0;
    for (const unsigned char *p = (const unsigned char *)u; *p && k < cap - 4; p++) {
        if ((*p >= '0' && *p <= '9') || (*p >= 'A' && *p <= 'Z') || (*p >= 'a' && *p <= 'z') || *p == '-' || *p == '.' || *p == '_' || *p == '~') o[k++] = *p;
        else { _snwprintf(o + k, 4, L"%%%02X", *p); k += 3; }
    }
    o[k] = 0;
}
static void pct_dec(const wchar_t *s, wchar_t *o, int cap) {
    char u[1500], d[1500]; w8(s, u, sizeof u); int k = 0;
    for (const char *p = u; *p && k < 1498; p++) {
        if (*p == '%' && isxdigit((unsigned char)p[1]) && isxdigit((unsigned char)p[2])) { char h[3] = { p[1], p[2], 0 }; d[k++] = (char)strtol(h, NULL, 16); p += 2; }
        else d[k++] = *p;
    }
    d[k] = 0; u8w(d, o, cap);
}
static void net_norm(NetSrc *n) {                                      /* nettoie l'adresse saisie, retire user:mot de passe@ integres a l'URL */
    wchar_t *u = n->url; while (*u == L' ') u++; if (u != n->url) memmove(n->url, u, (wcslen(u) + 1) * sizeof(wchar_t));
    size_t l = wcslen(n->url); while (l && (n->url[l - 1] == L' ' || n->url[l - 1] == L'"')) n->url[--l] = 0;
    if (n->url[0] == L'"') memmove(n->url, n->url + 1, wcslen(n->url) * sizeof(wchar_t));
    if (!_wcsnicmp(n->url, L"smb://", 6)) { wchar_t t[1100]; _snwprintf(t, 1099, L"\\\\%s", n->url + 6); t[1099] = 0; wcscpy(n->url, t); for (wchar_t *p = n->url; *p; p++) if (*p == L'/') *p = L'\\'; }
    else if (!_wcsnicmp(n->url, L"webdav://", 9) || !_wcsnicmp(n->url, L"dav://", 6)) { wchar_t t[1100]; const wchar_t *r = wcsstr(n->url, L"://") + 3; _snwprintf(t, 1099, L"http://%s", r); t[1099] = 0; wcscpy(n->url, t); }
    else if (!_wcsnicmp(n->url, L"webdavs://", 10) || !_wcsnicmp(n->url, L"davs://", 7)) { wchar_t t[1100]; const wchar_t *r = wcsstr(n->url, L"://") + 3; _snwprintf(t, 1099, L"https://%s", r); t[1099] = 0; wcscpy(n->url, t); }
    if ((!_wcsnicmp(n->url, L"mega.", 5) || !_wcsnicmp(n->url, L"www.mega.", 9)) && n->grp >= 0) { wchar_t t[1100]; _snwprintf(t, 1099, L"https://%s", n->url); t[1099] = 0; wcscpy(n->url, t); }
    int k = net_kind(n->url);
    if (k == 3) return;                                                /* lien MEGA : conserve tel quel (la cle suit le #) */
    if (k) {
        wchar_t *at = wcschr(n->url, L'@'), *sl = wcschr(n->url + 8, L'/');
        if (at && (!sl || at < sl)) {                                  /* user:pass@hote */
            wchar_t cred[300]; const wchar_t *st = wcsstr(n->url, L"://") + 3; size_t cl = (size_t)(at - st); if (cl > 299) cl = 299; wcsncpy(cred, st, cl); cred[cl] = 0;
            wchar_t *co = wcschr(cred, L':'); if (co) { *co = 0; pct_dec(co + 1, n->pass, 128); }
            pct_dec(cred, n->user, 128);
            wchar_t t[1100]; _snwprintf(t, 1099, L"%.*s%s", (int)(st - n->url), n->url, at + 1); t[1099] = 0; wcscpy(n->url, t);
        }
        l = wcslen(n->url); if (n->url[l - 1] != L'/' && l < 1098) { n->url[l] = L'/'; n->url[l + 1] = 0; }
        if (!wcschr(n->url + 8, L'/')) wcscat(n->url, L"/");
    } else {
        for (wchar_t *p = n->url; *p; p++) if (*p == L'/') *p = L'\\';
        l = wcslen(n->url); if (l && n->url[l - 1] != L'\\' && l < 1098) { n->url[l] = L'\\'; n->url[l + 1] = 0; }
    }
}
static MTree megaT;
static void net_parent(wchar_t *loc) {
    if (!_wcsnicmp(loc, L"mega:", 5)) {
        char h[32]; w8(loc + 5, h, sizeof h); MNode *nd = megaT.ok ? mg_find(&megaT, h) : NULL;
        if (!nd || !nd->p[0] || !strcmp(nd->p, megaT.top) || !strcmp(nd->p, megaT.root)) wcscpy(loc, netRoot); else { wchar_t w[24]; u8w(nd->p, w, 24); _snwprintf(loc, 1099, L"mega:%s", w); }
        return;
    }
    size_t l = wcslen(loc); if (l && (loc[l - 1] == L'\\' || loc[l - 1] == L'/')) loc[--l] = 0;
    wchar_t *a = wcsrchr(loc, L'\\'), *b = wcsrchr(loc, L'/'); wchar_t *c = a > b ? a : b; if (c) c[1] = 0;
    if (wcslen(loc) < wcslen(netRoot)) wcscpy(loc, netRoot);
}
static void net_join(const wchar_t *loc, const wchar_t *name, int dir, wchar_t *out, int cap) {
    if (net_kind(loc)) { wchar_t e[800]; pct_enc(name, e, 800); _snwprintf(out, cap - 1, L"%s%s%s", loc, e, dir ? L"/" : L""); }
    else _snwprintf(out, cap - 1, L"%s%s%s", loc, name, dir ? L"\\" : L"");
    out[cap - 1] = 0;
}
static void net_fname(const wchar_t *loc, wchar_t *out, int cap) {     /* dernier element du chemin, pour l'affichage */
    if (!_wcsnicmp(loc, L"mega:", 5)) { char h[32]; w8(loc + 5, h, sizeof h); MNode *nd = megaT.ok ? mg_find(&megaT, h) : NULL; if (nd) u8w(nd->name, out, cap); else wcsncpy(out, L"MEGA", cap); return; }
    wchar_t t[1100]; wcsncpy(t, loc, 1099); t[1099] = 0; size_t l = wcslen(t);
    if (l && (t[l - 1] == L'\\' || t[l - 1] == L'/')) t[--l] = 0;
    wchar_t *a = wcsrchr(t, L'\\'), *b = wcsrchr(t, L'/'); wchar_t *c = a > b ? a : b;
    wchar_t r[300]; wcsncpy(r, c ? c + 1 : t, 299); r[299] = 0;
    if (net_kind(loc)) pct_dec(r, out, cap); else { wcsncpy(out, r, cap - 1); out[cap - 1] = 0; }
}

/* ----- persistance : reseaux.txt a cote de l'exe (hors du dossier iptv : jamais exporte dans les zip) ----- */
static void net_path(wchar_t *p) { exe_dir(p); wcscat(p, L"\\reseaux.txt"); }
static void net_load(void) {
    nNets = 0; wchar_t p[MAX_PATH]; net_path(p); char *t = read_all(p); if (!t) return;
    char *s = t;
    while (*s && nNets < 64) {
        char *e = strchr(s, '\n'); if (e) *e = 0;
        size_t l = strlen(s); while (l && s[l - 1] == '\r') s[--l] = 0;
        char *f[7] = { s, "", "", "", "", "", "" }; int k = 1; char *q = s;
        while (k < 7 && (q = strchr(q, '\t'))) { *q++ = 0; f[k++] = q; }
        if (k >= 3 && f[0][0]) {
            NetSrc *n = &nets[nNets++]; memset(n, 0, sizeof *n);
            u8w(f[0], n->name, 96); n->video = f[1][0] == 'V'; u8w(f[2], n->url, 1100); u8w(f[3], n->user, 128); net_pw_dec(f[4], n->pass, 128); n->insecure = f[5][0] == '1'; n->grp = -1; net_norm(n);
            n->grp = f[6][0] == '0' ? 0 : f[6][0] == '1' ? 1 : (net_kind(n->url) == 0 && !net_is_unc(n->url)) ? 0 : 1;
        }
        s = e ? e + 1 : s + strlen(s);
    }
    free(t);
}
static void net_save(void) {
    wchar_t p[MAX_PATH]; net_path(p);
    HANDLE h = CreateFileW(p, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL); if (h == INVALID_HANDLE_VALUE) return;
    for (int i = 0; i < nNets; i++) {
        char n[300], u[3300], us[400], hx[1500], line[5600]; w8(nets[i].name, n, sizeof n); w8(nets[i].url, u, sizeof u); w8(nets[i].user, us, sizeof us);
        net_pw_enc(nets[i].pass, hx, sizeof hx);
        int l = snprintf(line, sizeof line, "%s\t%c\t%s\t%s\t%s\t%d\t%d\r\n", n, nets[i].video ? 'V' : 'A', u, us, hx, nets[i].insecure, nets[i].grp); DWORD w; WriteFile(h, line, l, &w, NULL);
    }
    CloseHandle(h);
}

/* ----- types de fichiers lus ----- */
static int net_is_media(const wchar_t *nm, int video) {
    static const wchar_t *A[] = { L"mp3", L"flac", L"wav", L"ogg", L"oga", L"opus", L"m4a", L"aac", L"wma", L"ape", L"alac", L"aif", L"aiff", L"mka", L"mpc", L"wv", L"dsf", L"dff", L"ac3", L"eac3", L"dts", L"mp2", L"m4b", L"weba", L"tta", NULL };
    static const wchar_t *V[] = { L"mkv", L"mp4", L"avi", L"mov", L"wmv", L"flv", L"webm", L"m4v", L"ts", L"m2ts", L"mts", L"mpg", L"mpeg", L"vob", L"divx", L"3gp", L"ogv", L"rmvb", L"asf", L"mxf", L"iso", NULL };
    const wchar_t *d = wcsrchr(nm, L'.'); if (!d) return 0; d++;
    const wchar_t **L = video ? V : A; for (int i = 0; L[i]; i++) if (!_wcsicmp(d, L[i])) return 1;
    return 0;
}

/* ----- listage d'un dossier ----- */
enum { NL_FAIL = 0, NL_OK = 1, NL_AUTH = 2, NL_CERT = 3 };
static DWORD net_lasterr;
static int ents_add_h(const wchar_t *nm, int dir, const char *h) {
    if (!nm[0] || !wcscmp(nm, L".") || !wcscmp(nm, L"..")) return 1;
    if (nEnt >= capEnt) { int nc = capEnt ? capEnt * 2 : 512; if (nc > 20000) nc = 20000; if (nEnt >= nc) return 0;
        NEnt *p = (NEnt *)realloc(nEnts, (size_t)nc * sizeof(NEnt)); if (!p) return 0; nEnts = p; capEnt = nc; }
    wcsncpy(nEnts[nEnt].name, nm, 259); nEnts[nEnt].name[259] = 0; nEnts[nEnt].dir = dir; strncpy(nEnts[nEnt].h, h ? h : "", 15); nEnts[nEnt].h[15] = 0; nEnt++; return 1;
}
static int ents_add(const wchar_t *nm, int dir) { return ents_add_h(nm, dir, NULL); }
static int ent_cmp(const void *a, const void *b) { return StrCmpLogicalW(((const NEnt *)a)->name, ((const NEnt *)b)->name); }

/* ----- MEGA : reseau, arbre, flux dechiffre ----- */
/* ---- reseau MEGA : API JSON (g.api.mega.co.nz) ---- */
static unsigned mgSeq;
static char *mg_api(const char *root, const char *json) {                  /* retourne la reponse (malloc) ou NULL */
    char path[160]; mgSeq++; if (!mgSeq) mgSeq = 1;
    if (root && root[0]) snprintf(path, sizeof path, "/cs?id=%u&n=%s", (unsigned)(GetTickCount() ^ (mgSeq * 2654435761u)), root); else snprintf(path, sizeof path, "/cs?id=%u", (unsigned)(GetTickCount() ^ (mgSeq * 2654435761u)));
    HINTERNET hi = InternetOpenA("Mozilla/5.0 LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0); if (!hi) return NULL;
    DWORD to = 20000; InternetSetOptionA(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionA(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
    HINTERNET hc = InternetConnectA(hi, "g.api.mega.co.nz", 443, NULL, NULL, INTERNET_SERVICE_HTTP, 0, 0); char *res = NULL;
    if (hc) {
        HINTERNET hr = HttpOpenRequestA(hc, "POST", path, NULL, NULL, NULL, INTERNET_FLAG_SECURE | INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE | INTERNET_FLAG_NO_UI, 0);
        if (hr) {
            if (HttpSendRequestA(hr, "Content-Type: application/json\r\n", (DWORD)-1, (LPVOID)json, (DWORD)strlen(json))) {
                size_t cap = 65536, len = 0; char *b = (char *)malloc(cap); DWORD got;
                while (b && len < 24u * 1024 * 1024) {
                    if (len + 32768 + 1 > cap) { cap *= 2; char *nb = (char *)realloc(b, cap); if (!nb) break; b = nb; }
                    if (!InternetReadFile(hr, b + len, 32768, &got) || !got) break; len += got;
                }
                if (b) { b[len] = 0; res = b; }
            }
            InternetCloseHandle(hr);
        }
        InternetCloseHandle(hc);
    }
    InternetCloseHandle(hi); return res;
}
static int mg_errcode(const char *r) { while (*r == ' ' || *r == '[') r++; return (*r == '-' && isdigit((unsigned char)r[1])) ? atoi(r) : 0; }
static int mgHttpSt, mgStreamErr;                                         /* derniere erreur de lecture MEGA (diagnostic) */
static const wchar_t *mg_errmsg(int c) {
    switch (c) {
    case -9: return L"Lien MEGA introuvable (supprimé ou expiré).";
    case -16: return L"Lien MEGA bloqué (violation des conditions d'utilisation).";
    case -17: return L"Quota de transfert MEGA dépassé : réessayez plus tard.";
    case -18: return L"Contenu MEGA temporairement indisponible.";
    case -3: case -4: return L"Serveur MEGA occupé : réessayez dans un instant.";
    case -11: case -15: return L"Accès refusé par MEGA (clé de lien invalide ?).";
    case 29001: return L"Lien MEGA invalide ou incomplet (clé de déchiffrement manquante ?).";
    case 29002: return L"Impossible de joindre MEGA (réseau, proxy ou pare-feu).";
    case 29004: { static wchar_t m4[200]; _snwprintf(m4, 199, L"MEGA n'a pas fourni d'adresse de téléchargement%s.", mgHttpSt ? L" (réponse inattendue)" : L""); m4[199] = 0; return m4; }
    case 29005: { static wchar_t m5[260]; _snwprintf(m5, 259, L"Le serveur de téléchargement MEGA a refusé la lecture (code HTTP %d).%s", mgHttpSt, mgHttpSt == 509 ? L"\nQuota de transfert gratuit atteint : réessayez plus tard." : L""); m5[259] = 0; return m5; }
    case 29003: { static wchar_t m29[300]; _snwprintf(m29, 299, L"Le contenu MEGA n'a pas pu être déchiffré (clé de lien incorrecte ?).\n[diag : %d éléments reçus, %d clés lues, %d noms lus]", mgDiagTot, mgDiagK, mgDiagOk); m29[299] = 0; return m29; }
    }
    return L"Erreur MEGA.";
}
static char *mg_api_retry(const char *root, const char *json) {
    for (int i = 0; i < 3; i++) { char *r = mg_api(root, json); if (!r) return NULL; int c = mg_errcode(r); if (c == -3 || c == -4) { free(r); Sleep(700); continue; } return r; }
    return NULL;
}

/* ---- arbre en cache (une source a la fois) ---- */
static wchar_t megaTUrl[1100], megaTPass[128];
static int mega_tree_load(const wchar_t *urlW, const wchar_t *passW, DWORD *err) {   /* 1 ok, 2 mot de passe requis/faux, 0 echec (err renseigne) */
    if (megaT.ok && !wcscmp(megaTUrl, urlW) && !wcscmp(megaTPass, passW)) return 1;
    mg_free(&megaT); megaTUrl[0] = 0;
    char url[1200], pw[300]; w8(urlW, url, sizeof url); w8(passW, pw, sizeof pw);
    MLink L; if (!mg_parse_link(url, &L)) { *err = 29001; return 0; }
    if (L.needPass) { if (!pw[0]) return 2; int r = mg_unlock(&L, pw); if (r < 0) return 2; if (r == 0) { *err = 29001; return 0; } }
    char json[160], *resp;
    if (L.type == 0) {
        snprintf(json, sizeof json, "[{\"a\":\"f\",\"c\":1,\"r\":1}]"); resp = mg_api_retry(L.handle, json);
        if (!resp) { *err = 29002; return 0; }
        int c = mg_errcode(resp); if (c) { free(resp); *err = (DWORD)(30000 - c); return 0; }
        BYTE master[16]; memcpy(master, L.key, 16); strncpy(megaT.root, L.handle, 15);
        int ok = mg_parse_f(resp, master, &megaT); free(resp);
        if (!ok) { mg_free(&megaT); *err = 29003; return 0; }
    } else {
        snprintf(json, sizeof json, "[{\"a\":\"g\",\"g\":1,\"p\":\"%s\",\"ssl\":1}]", L.handle); resp = mg_api_retry(NULL, json);
        if (!resp) { *err = 29002; return 0; }
        int c = mg_errcode(resp); if (c) { free(resp); *err = (DWORD)(30000 - c); return 0; }
        char at[1500], sz[32]; mg_jget(resp, "at", at, sizeof at); mg_jget(resp, "s", sz, sizeof sz); free(resp);
        MNode *n = mg_add(&megaT); if (!n) { *err = 29002; return 0; }
        strncpy(n->h, L.handle, 15); n->dir = 0; n->size = atoll(sz); memcpy(n->key, L.key, 32); n->klen = 32; strncpy(megaT.root, L.handle, 15); megaT.isFile = 1;
        if (!mg_attr_name(n->key, 32, at, n->name, sizeof n->name)) { mg_free(&megaT); *err = 29003; return 0; }
    }
    megaT.ok = 1; wcscpy(megaTUrl, urlW); wcscpy(megaTPass, passW); return 1;
}

/* ---- flux : serveur HTTP local 127.0.0.1 qui dechiffre a la volee (lecture + deplacement dans la video) ---- */
typedef struct { int used; DWORD token; char root[16]; int isFile; char h[16]; BYTE key[16], nonce[8]; long long size; char url[900]; DWORD urlTick; } MStream;
static MStream mstr[8]; static int mstrNext; static SOCKET mgSock = INVALID_SOCKET; static int mgPort; static CRITICAL_SECTION mgCs; static int mgCsInit;
static int mg_stream_url(int idx) {                                         /* (re)demande l'adresse de telechargement ; 1 si ok */
    MStream *s = &mstr[idx]; if (s->url[0] && GetTickCount() - s->urlTick < 3000000) return 1;
    char json[200]; if (s->isFile) snprintf(json, sizeof json, "[{\"a\":\"g\",\"g\":1,\"p\":\"%s\",\"ssl\":1}]", s->h); else snprintf(json, sizeof json, "[{\"a\":\"g\",\"g\":1,\"n\":\"%s\",\"ssl\":1}]", s->h);
    char *r = mg_api_retry(s->isFile ? NULL : s->root, json); if (!r) { mgStreamErr = 29002; return 0; }
    char u[900]; int ec = mg_errcode(r); int ok = !ec && mg_jget(r, "g", u, sizeof u) && !strncmp(u, "http", 4); free(r); if (!ok) { mgStreamErr = ec ? ec : 29004; return 0; }
    strcpy(s->url, u); s->urlTick = GetTickCount(); return 1;
}
static int sock_send_ok(SOCKET c, const char *b, int n) { while (n > 0) { int r = send(c, b, n, 0); if (r <= 0) return 0; b += r; n -= r; } return 1; }
#define SEND_STR(c, s) sock_send_ok(c, s, (int)strlen(s))
static DWORD WINAPI mg_conn_thread(LPVOID p) {
    SOCKET c = (SOCKET)(UINT_PTR)p; char req[8192]; int n = 0;
    while (n < (int)sizeof req - 1) { int r = recv(c, req + n, (int)sizeof req - 1 - n, 0); if (r <= 0) goto done; n += r; req[n] = 0; if (strstr(req, "\r\n\r\n")) break; }
    int head = !strncmp(req, "HEAD ", 5); if (!head && strncmp(req, "GET ", 4)) { SEND_STR(c, "HTTP/1.1 405 Method Not Allowed\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"); goto done; }
    {
        const char *path = strchr(req, ' ') + 1; int idx = -1; unsigned tok = 0; char *dash;
        if (*path == '/') { idx = atoi(path + 1); dash = strchr(path + 1, '-'); if (dash) tok = (unsigned)strtoul(dash + 1, NULL, 16); }
        if (idx < 0 || idx >= 8 || !mstr[idx].used || mstr[idx].token != tok) { SEND_STR(c, "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"); goto done; }
        MStream st; EnterCriticalSection(&mgCs); int okurl = mg_stream_url(idx); st = mstr[idx]; LeaveCriticalSection(&mgCs);
        if (!okurl) { SEND_STR(c, "HTTP/1.1 503 Service Unavailable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"); goto done; }
        long long total = st.size, s = 0, e = total - 1; int ranged = 0;
        const char *rg = strstr(req, "\r\nRange:"); if (!rg) rg = strstr(req, "\r\nrange:");
        if (rg) { const char *b = strstr(rg, "bytes="); if (b) { b += 6; long long a = -1, z = -1; if (*b != '-') a = _atoi64(b); const char *d = strchr(b, '-'); if (d && d[1] >= '0' && d[1] <= '9') z = _atoi64(d + 1);
            if (a < 0 && z > 0) { s = total - z; if (s < 0) s = 0; } else if (a >= 0) { s = a; if (z >= 0 && z < total) e = z; } ranged = 1; } }
        if (s >= total) { SEND_STR(c, "HTTP/1.1 416 Range Not Satisfiable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"); goto done; }
        if (e >= total) e = total - 1;
        HINTERNET hi = NULL, hu = NULL; long long as = s & ~15LL;
        for (int attempt = 0; attempt < 2 && !hu; attempt++) {
            char url[1100]; snprintf(url, sizeof url, "%s/%lld-%lld", st.url, as, e);
            hi = InternetOpenA("Mozilla/5.0 LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0); if (!hi) break;
            DWORD to = 20000; InternetSetOptionA(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionA(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
            hu = InternetOpenUrlA(hi, url, NULL, 0, INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE | INTERNET_FLAG_NO_UI, 0);
            DWORD code = 0, cl = sizeof code; if (hu) HttpQueryInfoA(hu, HTTP_QUERY_STATUS_CODE | HTTP_QUERY_FLAG_NUMBER, &code, &cl, NULL);
            if (!hu || (code != 200 && code != 206)) { if (hu) InternetCloseHandle(hu); hu = NULL; InternetCloseHandle(hi); hi = NULL;
                EnterCriticalSection(&mgCs); mstr[idx].url[0] = 0; okurl = mg_stream_url(idx); st = mstr[idx]; LeaveCriticalSection(&mgCs); if (!okurl) break; }
        }
        if (!hu) { SEND_STR(c, "HTTP/1.1 502 Bad Gateway\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"); if (hi) InternetCloseHandle(hi); goto done; }
        char hd[400]; int hl;
        if (ranged) hl = snprintf(hd, sizeof hd, "HTTP/1.1 206 Partial Content\r\nContent-Type: application/octet-stream\r\nAccept-Ranges: bytes\r\nContent-Range: bytes %lld-%lld/%lld\r\nContent-Length: %lld\r\nConnection: close\r\n\r\n", s, e, total, e - s + 1);
        else hl = snprintf(hd, sizeof hd, "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nAccept-Ranges: bytes\r\nContent-Length: %lld\r\nConnection: close\r\n\r\n", total);
        if (!sock_send_ok(c, hd, hl)) { InternetCloseHandle(hu); InternetCloseHandle(hi); goto done; }
        if (!head) {
            BYTE *buf = (BYTE *)malloc(65536); long long pos = as, left = e - s + 1;
            while (buf && left > 0) {
                DWORD got = 0; if (!InternetReadFile(hu, buf, 65536, &got) || !got) break;
                if (!mg_ctr_xor(st.key, st.nonce, pos, buf, (int)got)) break;
                int skip = 0; if (pos < s) { skip = (int)(s - pos); if (skip > (int)got) skip = (int)got; }
                int cnt = (int)got - skip; if ((long long)cnt > left) cnt = (int)left; pos += got;
                if (cnt > 0) { if (!sock_send_ok(c, (const char *)buf + skip, cnt)) break; left -= cnt; }
            }
            free(buf);
        }
        InternetCloseHandle(hu); InternetCloseHandle(hi);
    }
done:
    shutdown(c, SD_BOTH); closesocket(c); return 0;
}
static DWORD WINAPI mg_accept_thread(LPVOID p) {
    (void)p;
    for (;;) { SOCKET c = accept(mgSock, NULL, NULL); if (c == INVALID_SOCKET) break; HANDLE h = CreateThread(NULL, 0, mg_conn_thread, (LPVOID)(UINT_PTR)c, 0, NULL); if (h) CloseHandle(h); else closesocket(c); }
    return 0;
}
static int mg_proxy_start(void) {
    if (mgSock != INVALID_SOCKET) return 1;
    if (!mgCsInit) { InitializeCriticalSection(&mgCs); mgCsInit = 1; }
    WSADATA wd; if (WSAStartup(MAKEWORD(2, 2), &wd)) return 0;
    SOCKET s = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP); if (s == INVALID_SOCKET) return 0;
    struct sockaddr_in a; memset(&a, 0, sizeof a); a.sin_family = AF_INET; a.sin_addr.s_addr = htonl(INADDR_LOOPBACK); a.sin_port = 0;
    if (bind(s, (struct sockaddr *)&a, sizeof a) || listen(s, 8)) { closesocket(s); return 0; }
    int al = sizeof a; getsockname(s, (struct sockaddr *)&a, &al); mgPort = ntohs(a.sin_port); mgSock = s;
    HANDLE h = CreateThread(NULL, 0, mg_accept_thread, NULL, 0, NULL); if (h) CloseHandle(h);
    return 1;
}
/* enregistre un fichier du dossier MEGA courant ; renvoie l'adresse locale a donner au lecteur (ou 0) */
static int mg_register(const MNode *n, wchar_t *outUrl, int cap) {
    if (!mg_proxy_start() || !megaT.ok) return 0;
    BYTE k16[16], nonce[8]; mg_file_iv(n->key, k16, nonce);
    EnterCriticalSection(&mgCs);
    int i = mstrNext++ & 7; MStream *s = &mstr[i]; memset(s, 0, sizeof *s);
    s->used = 1; s->token = (GetTickCount() * 2654435761u) ^ (DWORD)GetCurrentThreadId() ^ (DWORD)(UINT_PTR)n; if (!s->token) s->token = 1;
    strncpy(s->root, megaT.root, 15); s->isFile = megaT.isFile; strncpy(s->h, n->h, 15); memcpy(s->key, k16, 16); memcpy(s->nonce, nonce, 8); s->size = n->size;
    DWORD tk = s->token; LeaveCriticalSection(&mgCs);
    mgStreamErr = 0; mgHttpSt = 0;                                           /* pre-verification : adresse de telechargement + reponse du serveur MEGA */
    EnterCriticalSection(&mgCs); int pre = mg_stream_url(i); char purl[1100]; snprintf(purl, sizeof purl, "%s/0-15", s->url); LeaveCriticalSection(&mgCs);
    if (!pre) { mstr[i].used = 0; return 0; }
    { HINTERNET hi = InternetOpenA("Mozilla/5.0 LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0);
      if (hi) { DWORD to = 15000; InternetSetOptionA(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionA(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
        HINTERNET hu = InternetOpenUrlA(hi, purl, NULL, 0, INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE | INTERNET_FLAG_NO_UI, 0);
        if (!hu) { mgStreamErr = 29002; InternetCloseHandle(hi); mstr[i].used = 0; return 0; }
        DWORD st = 0, sl = sizeof st; HttpQueryInfoA(hu, HTTP_QUERY_STATUS_CODE | HTTP_QUERY_FLAG_NUMBER, &st, &sl, NULL);
        InternetCloseHandle(hu); InternetCloseHandle(hi);
        if (st != 200 && st != 206) { mgHttpSt = (int)st; mgStreamErr = 29005; mstr[i].used = 0; return 0; } } }
    wchar_t w[400], e[800]; u8w(n->name, w, 400); pct_enc(w, e, 800);
    _snwprintf(outUrl, cap - 1, L"http://127.0.0.1:%d/%d-%lx/%s", mgPort, i, (unsigned long)tk, e); outUrl[cap - 1] = 0; return 1;
}

static int net_list_mega(NetSrc *s, const wchar_t *loc) {
    DWORD err = 0; int r = mega_tree_load(s->url, s->pass, &err);
    if (r == 2) { net_lasterr = 0; return NL_AUTH; }
    if (r == 0) { net_lasterr = err; return NL_FAIL; }
    char h[32]; if (!wcscmp(loc, L"mega:@")) strcpy(h, megaT.top[0] ? megaT.top : megaT.root); else w8(loc + 5, h, sizeof h);
    if (megaT.isFile) { for (int i = 0; i < megaT.cnt; i++) { wchar_t w[300]; u8w(megaT.n[i].name, w, 300); ents_add_h(w, 0, megaT.n[i].h); } return NL_OK; }
    for (int i = 0; i < megaT.cnt; i++) if (!strcmp(megaT.n[i].p, h)) { wchar_t w[300]; u8w(megaT.n[i].name, w, 300); ents_add_h(w, megaT.n[i].dir, megaT.n[i].h); }
    return NL_OK;
}

static wchar_t netConnShare[300], netConnUser[128];
static void net_unc_connect(const NetSrc *s, const wchar_t *loc) {     /* ouvre la session SMB avec les identifiants enregistres */
    if (!s->user[0]) return;
    wchar_t rem[300]; const wchar_t *a = wcschr(loc + 2, L'\\'); if (!a) return;
    const wchar_t *b = wcschr(a + 1, L'\\'); size_t n = b ? (size_t)(b - loc) : wcslen(loc); if (n > 299) n = 299; wcsncpy(rem, loc, n); rem[n] = 0;
    if (!_wcsicmp(rem, netConnShare) && !wcscmp(s->user, netConnUser)) return;
    NETRESOURCEW nr; memset(&nr, 0, sizeof nr); nr.dwType = RESOURCETYPE_DISK; nr.lpRemoteName = rem;
    DWORD r = WNetAddConnection2W(&nr, s->pass, s->user, 0);
    if (r == ERROR_SESSION_CREDENTIAL_CONFLICT || r == ERROR_ALREADY_ASSIGNED) { WNetCancelConnection2W(rem, 0, TRUE); r = WNetAddConnection2W(&nr, s->pass, s->user, 0); }
    if (r == NO_ERROR) { wcscpy(netConnShare, rem); wcscpy(netConnUser, s->user); } else netConnShare[0] = 0;
}
static int net_list_local(const NetSrc *s, const wchar_t *loc) {
    int unc = net_is_unc(loc); if (unc) net_unc_connect(s, loc);
    wchar_t pat[1210]; _snwprintf(pat, 1209, L"%s*", loc); pat[1209] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd);
    if (h == INVALID_HANDLE_VALUE) {
        DWORD e = GetLastError(); net_lasterr = e; if (e == ERROR_FILE_NOT_FOUND) return NL_OK;
        if (unc && (e == ERROR_ACCESS_DENIED || e == ERROR_LOGON_FAILURE || e == ERROR_SESSION_CREDENTIAL_CONFLICT || e == ERROR_BAD_USERNAME || e == 1244 || e == 86 || e == ERROR_NOT_AUTHENTICATED || e == 1331 || e == 1326)) return NL_AUTH;
        return NL_FAIL;
    }
    do { if (fd.dwFileAttributes & (FILE_ATTRIBUTE_HIDDEN | FILE_ATTRIBUTE_SYSTEM)) continue; ents_add(fd.cFileName, (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0); } while (FindNextFileW(h, &fd));
    FindClose(h); return NL_OK;
}
static int net_crack(const wchar_t *loc, wchar_t *host, wchar_t *path, int *scheme, int *port) {
    URL_COMPONENTSW uc; memset(&uc, 0, sizeof uc); uc.dwStructSize = sizeof uc;
    uc.lpszHostName = host; uc.dwHostNameLength = 256; uc.lpszUrlPath = path; uc.dwUrlPathLength = 1100;
    if (!InternetCrackUrlW(loc, 0, 0, &uc)) return 0;
    *scheme = (int)uc.nScheme; *port = (int)uc.nPort; if (!path[0]) wcscpy(path, L"/"); return 1;
}
static int net_list_ftp(const NetSrc *s, const wchar_t *loc) {
    wchar_t host[260], path[1110]; int sc, port; if (!net_crack(loc, host, path, &sc, &port)) { net_lasterr = ERROR_INVALID_PARAMETER; return NL_FAIL; }
    HINTERNET hi = InternetOpenW(L"LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0); if (!hi) return NL_FAIL;
    DWORD to = 12000; InternetSetOptionW(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionW(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
    HINTERNET hc = InternetConnectW(hi, host, (INTERNET_PORT)(port ? port : 21), s->user[0] ? s->user : NULL, s->user[0] ? s->pass : NULL, INTERNET_SERVICE_FTP, INTERNET_FLAG_PASSIVE, 0);
    if (!hc) { DWORD e = GetLastError(); net_lasterr = e; InternetCloseHandle(hi); return (e == ERROR_INTERNET_LOGIN_FAILURE || e == ERROR_INTERNET_INCORRECT_PASSWORD || e == ERROR_INTERNET_INCORRECT_USER_NAME) ? NL_AUTH : NL_FAIL; }
    wchar_t dir[1110]; pct_dec(path, dir, 1110); int r = NL_OK;
    if (!FtpSetCurrentDirectoryW(hc, dir)) { net_lasterr = GetLastError(); r = s->user[0] ? NL_FAIL : NL_AUTH; }
    else {
        WIN32_FIND_DATAW fd; HINTERNET hf = FtpFindFirstFileW(hc, L"*", &fd, INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE, 0);
        if (hf) { do { ents_add(fd.cFileName, (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0); } while (InternetFindNextFileW(hf, &fd)); InternetCloseHandle(hf); }
        else if (GetLastError() != ERROR_NO_MORE_FILES) { net_lasterr = GetLastError(); r = NL_FAIL; }
    }
    InternetCloseHandle(hc); InternetCloseHandle(hi); return r;
}

/* WebDAV : PROPFIND Depth 1, lecture tolerante du XML (prefixe d:, D:, ou aucun) */
static const char *xml_tag(const char *s, const char *name, int close) {
    size_t ln = strlen(name);
    for (; s && (s = strchr(s, '<')); s++) {
        const char *q = s + 1;
        if (close) { if (*q != '/') continue; q++; } else if (*q == '/' || *q == '?' || *q == '!') continue;
        const char *c = q; while (*c && *c != '>' && *c != ' ' && *c != '/' && *c != ':') c++;
        if (*c == ':') q = c + 1;
        if (!strncmp(q, name, ln) && (q[ln] == '>' || q[ln] == ' ' || q[ln] == '/' || q[ln] == '\r' || q[ln] == '\n')) return s;
    }
    return NULL;
}
static void xml_unesc(char *s) {
    static const char *E[] = { "&amp;", "&lt;", "&gt;", "&quot;", "&apos;" }; static const char R[] = { '&', '<', '>', '"', '\'' };
    char *o = s; while (*s) { int hit = 0; if (*s == '&') for (int i = 0; i < 5; i++) { size_t l = strlen(E[i]); if (!strncmp(s, E[i], l)) { *o++ = R[i]; s += l; hit = 1; break; } } if (!hit) *o++ = *s++; }
    *o = 0;
}
static void dav_parse(const char *x, const wchar_t *reqPath) {
    size_t n = strlen(x); char *lx = (char *)malloc(n + 1); if (!lx) return;
    for (size_t i = 0; i <= n; i++) lx[i] = (char)tolower((unsigned char)x[i]);
    wchar_t req[1110]; pct_dec(reqPath, req, 1110); { size_t l = wcslen(req); while (l > 1 && req[l - 1] == L'/') req[--l] = 0; }
    const char *p = lx;
    while ((p = xml_tag(p, "response", 0)) != NULL) {
        const char *end = xml_tag(p + 1, "response", 1); if (!end) end = lx + n;
        const char *hp = xml_tag(p, "href", 0);
        if (hp && hp < end) {
            const char *hs = strchr(hp, '>');
            if (hs) { hs++; const char *he = strchr(hs, '<');
                if (he && he < end) {
                    char href[1500]; size_t hl = (size_t)(he - hs); if (hl > 1499) hl = 1499; memcpy(href, x + (hs - lx), hl); href[hl] = 0; xml_unesc(href);
                    char *pa = href; if (!strncmp(pa, "http", 4)) { char *r = strstr(pa, "://"); if (r) { r = strchr(r + 3, '/'); pa = r ? r : (char *)"/"; } }
                    wchar_t w[1500], dec[1500]; u8w(pa, w, 1500); pct_dec(w, dec, 1500);
                    size_t l = wcslen(dec); while (l > 1 && dec[l - 1] == L'/') dec[--l] = 0;
                    if (wcscmp(dec, req)) {
                        const char *cp = xml_tag(p, "collection", 0); int isdir = cp && cp < end;
                        wchar_t *sl = wcsrchr(dec, L'/'); ents_add(sl ? sl + 1 : dec, isdir);
                    }
                } }
        }
        p = end;
    }
    free(lx);
}
static void b64(const unsigned char *in, int n, char *o) {
    static const char T[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"; int k = 0;
    for (int i = 0; i < n; i += 3) {
        unsigned v = in[i] << 16 | (i + 1 < n ? in[i + 1] << 8 : 0) | (i + 2 < n ? in[i + 2] : 0);
        o[k++] = T[v >> 18 & 63]; o[k++] = T[v >> 12 & 63]; o[k++] = i + 1 < n ? T[v >> 6 & 63] : '='; o[k++] = i + 2 < n ? T[v & 63] : '=';
    }
    o[k] = 0;
}
static int net_list_dav(NetSrc *s, const wchar_t *loc) {
    wchar_t host[260], path[1110]; int sc, port; if (!net_crack(loc, host, path, &sc, &port)) { net_lasterr = ERROR_INVALID_PARAMETER; return NL_FAIL; }
    int https = sc == INTERNET_SCHEME_HTTPS;
    HINTERNET hi = InternetOpenW(L"LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0); if (!hi) return NL_FAIL;
    DWORD to = 15000; InternetSetOptionW(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionW(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
    HINTERNET hc = InternetConnectW(hi, host, (INTERNET_PORT)(port ? port : (https ? 443 : 80)), NULL, NULL, INTERNET_SERVICE_HTTP, 0, 0);
    if (!hc) { net_lasterr = GetLastError(); InternetCloseHandle(hi); return NL_FAIL; }
    DWORD fl = INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE | INTERNET_FLAG_NO_UI | (https ? INTERNET_FLAG_SECURE : 0);
    if (https && s->insecure) fl |= INTERNET_FLAG_IGNORE_CERT_CN_INVALID | INTERNET_FLAG_IGNORE_CERT_DATE_INVALID;
    int r = NL_FAIL; char *buf = NULL; size_t len = 0;
    HINTERNET hr = HttpOpenRequestW(hc, L"PROPFIND", path, NULL, NULL, NULL, fl, 0);
    if (hr) {
        if (s->user[0]) { InternetSetOptionW(hr, INTERNET_OPTION_USERNAME, (LPVOID)s->user, (DWORD)wcslen(s->user)); InternetSetOptionW(hr, INTERNET_OPTION_PASSWORD, (LPVOID)s->pass, (DWORD)wcslen(s->pass)); }
        if (https && s->insecure) { DWORD f = 0, sz = sizeof f; InternetQueryOptionW(hr, INTERNET_OPTION_SECURITY_FLAGS, &f, &sz);
            f |= SECURITY_FLAG_IGNORE_UNKNOWN_CA | SECURITY_FLAG_IGNORE_REVOCATION | SECURITY_FLAG_IGNORE_CERT_CN_INVALID | SECURITY_FLAG_IGNORE_CERT_DATE_INVALID; InternetSetOptionW(hr, INTERNET_OPTION_SECURITY_FLAGS, &f, sizeof f); }
        static const char body[] = "<?xml version=\"1.0\" encoding=\"utf-8\"?><d:propfind xmlns:d=\"DAV:\"><d:prop><d:resourcetype/></d:prop></d:propfind>";
        wchar_t hdr[1200] = L"Depth: 1\r\nContent-Type: text/xml; charset=\"utf-8\"\r\n";
        if (s->user[0]) { char c8[300], e64[500]; wchar_t u[300], w64[500]; _snwprintf(u, 299, L"%s:%s", s->user, s->pass); u[299] = 0; w8(u, c8, sizeof c8); b64((unsigned char *)c8, (int)strlen(c8), e64);
            MultiByteToWideChar(CP_ACP, 0, e64, -1, w64, 500); _snwprintf(hdr + wcslen(hdr), 1100, L"Authorization: Basic %s\r\n", w64); hdr[1199] = 0; }
        if (!HttpSendRequestW(hr, hdr, (DWORD)-1, (LPVOID)body, (DWORD)strlen(body))) {
            DWORD e = GetLastError(); net_lasterr = e;
            if (e == ERROR_INTERNET_INVALID_CA || e == ERROR_INTERNET_SEC_CERT_CN_INVALID || e == ERROR_INTERNET_SEC_CERT_DATE_INVALID || e == ERROR_INTERNET_SEC_CERT_ERRORS || e == ERROR_INTERNET_SEC_CERT_REV_FAILED) r = NL_CERT;
            else if (e == ERROR_INTERNET_INCORRECT_PASSWORD || e == ERROR_INTERNET_LOGIN_FAILURE) r = NL_AUTH;
        } else {
            DWORD code = 0, cl = sizeof code; HttpQueryInfoW(hr, HTTP_QUERY_STATUS_CODE | HTTP_QUERY_FLAG_NUMBER, &code, &cl, NULL);
            if (code == 207 || code == 200) {
                size_t cap = 65536; buf = (char *)malloc(cap); DWORD got;
                while (buf && len < 8u * 1024 * 1024) {
                    if (len + 32768 > cap) { cap *= 2; char *nb = (char *)realloc(buf, cap); if (!nb) break; buf = nb; }
                    if (!InternetReadFile(hr, buf + len, 32768, &got) || !got) break; len += got;
                }
                if (buf) { buf[len] = 0; dav_parse(buf, path); r = NL_OK; }
            } else if (code == 401 || code == 403) { net_lasterr = code; r = NL_AUTH; }
            else net_lasterr = 20000 + code;
        }
        InternetCloseHandle(hr);
    } else net_lasterr = GetLastError();
    free(buf); InternetCloseHandle(hc); InternetCloseHandle(hi); return r;
}
static int net_list(NetSrc *s, const wchar_t *loc) {
    nEnt = 0; int k = net_kind(loc); HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); net_lasterr = 0;
    int r = k == 1 ? net_list_ftp(s, loc) : k == 2 ? net_list_dav(s, loc) : k == 3 ? net_list_mega(s, loc) : net_list_local(s, loc);
    SetCursor(old);
    if (r == NL_OK && nEnt > 1) qsort(nEnts, nEnt, sizeof(NEnt), ent_cmp);
    return r;
}

/* ----- authentification : dialogue identifiant / mot de passe, enregistre (chiffre) ----- */
static wchar_t *trim(wchar_t *u);
static int dlg_pwd_ask(const wchar_t *ttl, const wchar_t *userLabel, NetSrc *s, int keepPassIfEmpty) {
    dlgOwner = net_owner(); wcscpy(dlgPreName, s->user); dlgPwd = 1;
    int ok = ask_entry(ttl, userLabel, L"Mot de passe  (enregistr\u00e9 chiffr\u00e9, li\u00e9 \u00e0 votre session Windows)", L"", L"OK");
    dlgOwner = NULL; if (!ok) return 0;
    wchar_t *u = trim(dlgName); wcsncpy(s->user, u, 127); s->user[127] = 0;
    if (!s->user[0]) { s->pass[0] = 0; return 1; }
    if (dlgUrl[0] || !keepPassIfEmpty) { wcsncpy(s->pass, dlgUrl, 127); s->pass[127] = 0; }
    return 1;
}
static int net_ask_login(NetSrc *s) {
    wchar_t t[200]; _snwprintf(t, 199, L"Authentification \u2014 %s", s->name); t[199] = 0;
    return dlg_pwd_ask(t, L"Utilisateur  (DOMAINE\\utilisateur pour un partage Windows)", s, 0);
}
static int mega_ask_pass(NetSrc *s) {
    wchar_t t[200]; _snwprintf(t, 199, L"Lien MEGA prot\u00e9g\u00e9 \u2014 %s", s->name); t[199] = 0;
    dlgOwner = net_owner(); dlgPwd = 2;
    int ok = ask_entry(t, L"Mot de passe du lien MEGA", L"", L"", L"OK"); dlgOwner = NULL; if (!ok) return 0;
    wcsncpy(s->pass, dlgName, 127); s->pass[127] = 0; return 1;
}
static int net_fetch(NetSrc *s, const wchar_t *loc) {                 /* liste "loc" ; demande l'authentification / le certificat si besoin */
    for (int tries = 0; tries < 4; tries++) {
        int r = net_list(s, loc);
        if (r == NL_OK) { wcscpy(netListed, loc); return 1; }
        if (r == NL_AUTH && tries < 3) { if (!(net_kind(s->url) == 3 ? mega_ask_pass(s) : net_ask_login(s))) return 0; netConnShare[0] = 0; net_save(); continue; }
        if (r == NL_CERT && !s->insecure) {
            if (MessageBoxW(net_owner(), L"Le certificat du serveur n'est pas reconnu (auto-sign\u00e9, expir\u00e9 ou nom diff\u00e9rent).\n\nContinuer quand m\u00eame avec cette source ?", L"R\u00e9seaux", MB_YESNO | MB_ICONWARNING) == IDYES) { s->insecure = 1; net_save(); continue; }
            return 0;
        }
        break;
    }
    wchar_t sysmsg[300] = L"", m[800]; DWORD e = net_lasterr;
    if (e >= 29000) wcsncpy(sysmsg, mg_errmsg(e >= 30000 ? -(int)(e - 30000) : (int)e), 299);
    else if (e >= 20000) _snwprintf(sysmsg, 299, L"R\u00e9ponse du serveur : HTTP %lu", e - 20000);
    else if (!FormatMessageW(FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_FROM_HMODULE | FORMAT_MESSAGE_IGNORE_INSERTS, GetModuleHandleW(L"wininet.dll"), e, 0, sysmsg, 299, NULL)) _snwprintf(sysmsg, 299, L"Code d'erreur %lu", e);
    sysmsg[299] = 0; { size_t l = wcslen(sysmsg); while (l && (sysmsg[l - 1] == L'\r' || sysmsg[l - 1] == L'\n' || sysmsg[l - 1] == L' ')) sysmsg[--l] = 0; }
    _snwprintf(m, 799, L"Impossible d'ouvrir \u00ab %s \u00bb.\n\n%s", s->name, sysmsg); m[799] = 0;
    MessageBoxW(net_owner(), m, L"R\u00e9seaux", MB_ICONERROR); return 0;
}

/* ----- menus : source > dossier > sous-dossier > media ----- */
static void net_set_folder_name(void) { if (!wcscmp(netLoc, netRoot)) netFolderName[0] = 0; else net_fname(netLoc, netFolderName, 260); }
static void net_add_grouped(HMENU m, int wantDir, int baseId, const wchar_t *prefix) {
    int n = 0; for (int i = 0; i < nEnt; i++) if (nEnts[i].dir == wantDir && (wantDir || net_is_media(nEnts[i].name, nets[netSrc].video))) n++;
    if (!n) return;
    if (n <= 70) {
        for (int i = 0; i < nEnt; i++) if (nEnts[i].dir == wantDir && (wantDir || net_is_media(nEnts[i].name, nets[netSrc].video))) {
            wchar_t e[300], t[320]; esc_amp(nEnts[i].name, e, 300); _snwprintf(t, 319, L"%s%s", prefix, e); t[319] = 0; AppendMenuW(m, MF_STRING, baseId + i, t); }
    } else for (int b = 0; b <= 26; b++) {
        HMENU sm = CreatePopupMenu(); int cnt = 0;
        for (int i = 0; i < nEnt; i++) {
            if (nEnts[i].dir != wantDir || (!wantDir && !net_is_media(nEnts[i].name, nets[netSrc].video))) continue;
            wchar_t ch = towupper(nEnts[i].name[0]); int idx = (ch >= L'A' && ch <= L'Z') ? ch - L'A' : 26;
            if (idx == b) { wchar_t e[300], t[320]; esc_amp(nEnts[i].name, e, 300); _snwprintf(t, 319, L"%s%s", prefix, e); t[319] = 0; AppendMenuW(sm, MF_STRING, baseId + i, t); cnt++; }
        }
        if (cnt) { wchar_t t[32]; if (b < 26) _snwprintf(t, 31, L"%c  (%d)", L'A' + b, cnt); else _snwprintf(t, 31, L"#  (%d)", cnt); t[31] = 0; AppendMenuW(m, MF_POPUP, (UINT_PTR)sm, t); }
        else DestroyMenu(sm);
    }
}
/* ----- lecture d'un media + enchainement automatique sur les fichiers suivants du dossier ----- */
static NEnt *netPl; static int nPl, plIdx, plSrc = -1; static wchar_t plLoc[1100]; static DWORD netPlGrace;
static int net_play_entry(NetSrc *s, const wchar_t *loc, const NEnt *e) {
    wchar_t tgt[2600], nm[300];
    if (net_kind(loc) == 3) {
        MNode *mn = megaT.ok ? mg_find(&megaT, e->h) : NULL;
        if (!mn || !mg_register(mn, tgt, 2600)) { wchar_t em[400]; _snwprintf(em, 399, L"Impossible de pr\u00e9parer la lecture MEGA.\n\n%s", mgStreamErr ? mg_errmsg(mgStreamErr) : L""); em[399] = 0; MessageBoxW(net_owner(), em, L"MEGA", MB_ICONERROR); return 0; }
    } else if (net_kind(loc) == 0) _snwprintf(tgt, 2599, L"%s%s", loc, e->name);
    else {
        wchar_t host[260], path[1110], eu[400] = L"", ep[400] = L"", cred[820] = L"", fn[800]; int sc, port; if (!net_crack(loc, host, path, &sc, &port)) return 0;
        if (s->user[0]) { pct_enc(s->user, eu, 400); if (s->pass[0]) { pct_enc(s->pass, ep, 400); _snwprintf(cred, 819, L"%s:%s@", eu, ep); } else _snwprintf(cred, 819, L"%s@", eu); cred[819] = 0; }
        pct_enc(e->name, fn, 800);
        wchar_t pt[40] = L""; if (port) _snwprintf(pt, 39, L":%d", port);
        _snwprintf(tgt, 2599, L"%s://%s%s%s%s%s", sc == INTERNET_SCHEME_FTP ? L"ftp" : sc == INTERNET_SCHEME_HTTPS ? L"https" : L"http", cred, host, pt, path, fn);
    }
    tgt[2599] = 0; load_file(tgt);
    wcsncpy(nm, e->name, 299); nm[299] = 0; wchar_t *d = wcsrchr(nm, L'.'); if (d && d != nm) *d = 0;
    wcsncpy(chanTitle, nm, 255); chanTitle[255] = 0; netPlActive = 1; netPlGrace = GetTickCount() + 2500; inval(); return 1;
}
static void net_play(int idx) {                                        /* idx : entree du dossier courant ; la liste des medias du dossier devient la liste de lecture */
    NetSrc *s = &nets[netSrc]; int cnt = 0, pos = 0;
    for (int i = 0; i < nEnt; i++) if (!nEnts[i].dir && net_is_media(nEnts[i].name, s->video)) cnt++;
    free(netPl); netPl = (NEnt *)malloc((size_t)(cnt ? cnt : 1) * sizeof(NEnt)); nPl = 0;
    if (netPl) for (int i = 0; i < nEnt; i++) if (!nEnts[i].dir && net_is_media(nEnts[i].name, s->video)) { if (i == idx) pos = nPl; netPl[nPl++] = nEnts[i]; }
    plIdx = pos; plSrc = netSrc; wcscpy(plLoc, netLoc);
    if (!net_play_entry(s, netLoc, &nEnts[idx])) { nPl = 0; plSrc = -1; }
}
static void net_play_next(void) {
    if (plSrc < 0 || plSrc >= nNets || plIdx + 1 >= nPl) { netPlActive = 0; return; }
    NetSrc *s = &nets[plSrc];
    if (net_kind(s->url) == 3) { DWORD err = 0; if (mega_tree_load(s->url, s->pass, &err) != 1) { netPlActive = 0; return; } }
    plIdx++; if (!net_play_entry(s, plLoc, &netPl[plIdx])) netPlActive = 0;
}
static void net_auto_check(void) {                                     /* appelee par le timer : fin de fichier -> fichier suivant du dossier */
    if (!netPlActive || GetTickCount() < netPlGrace) return;
    char *v = p_get_property_string(mpv, "eof-reached"); int eof = v && !strcmp(v, "yes"); if (v) p_free(v);
    if (eof) net_play_next();
}
static void net_media_menu(void) {
    if (netSrc < 0 || netSrc >= nNets) { net_src_menu(); return; }
    if (wcscmp(netListed, netLoc) && !net_fetch(&nets[netSrc], netLoc)) return;
    HMENU m = CreatePopupMenu(); int nf = 0;
    for (int i = 0; i < nEnt; i++) if (!nEnts[i].dir && net_is_media(nEnts[i].name, nets[netSrc].video)) nf++;
    AppendMenuW(m, MF_STRING, 1, L"\u25C2  Dossiers"); AppendMenuW(m, MF_SEPARATOR, 0, NULL);
    if (!nf) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, nets[netSrc].video ? L"Aucune vid\u00e9o dans ce dossier" : L"Aucun fichier audio dans ce dossier");
    else net_add_grouped(m, 0, 30000, L"");
    int c = run_menu(m, rChan);
    if (c == 1) net_browse(); else if (c >= 30000 && c < 50000) net_play(c - 30000);
}
static void net_browse(void) {
    if (netSrc < 0 || netSrc >= nNets) { net_src_menu(); return; }
    for (;;) {
        if (!net_fetch(&nets[netSrc], netLoc)) { if (wcscmp(netLoc, netRoot)) { net_parent(netLoc); netListed[0] = 0; net_set_folder_name(); inval(); } return; }
        net_set_folder_name(); inval();
        HMENU m = CreatePopupMenu(); int nd = 0, nf = 0;
        for (int i = 0; i < nEnt; i++) { if (nEnts[i].dir) nd++; else if (net_is_media(nEnts[i].name, nets[netSrc].video)) nf++; }
        wchar_t hd[320], e[300]; net_fname(netLoc, e, 300); _snwprintf(hd, 319, L"%s  \u2014  %s", nets[netSrc].name, wcscmp(netLoc, netRoot) ? e : L"racine"); hd[319] = 0;
        { wchar_t he[340]; esc_amp(hd, he, 340); AppendMenuW(m, MF_STRING | MF_GRAYED, 0, he); }
        if (wcscmp(netLoc, netRoot)) AppendMenuW(m, MF_STRING, 1, L"\u25C2  Dossier parent");
        if (nd) net_add_grouped(m, 1, 1000, L"\u25B8  ");
        AppendMenuW(m, MF_SEPARATOR, 0, NULL);
        { wchar_t t[120]; _snwprintf(t, 119, nets[netSrc].video ? L"\u25B6  Vid\u00e9os de ce dossier  (%d)" : L"\u266A  Musiques de ce dossier  (%d)", nf); t[119] = 0; AppendMenuW(m, MF_STRING | (nf ? 0 : MF_GRAYED), 2, t); }
        AppendMenuW(m, MF_STRING, 3, L"Actualiser");
        int c = run_menu(m, rCat);
        if (c == 1) { net_parent(netLoc); netListed[0] = 0; continue; }
        if (c >= 1000 && c < 21000) { wchar_t nl[1300]; if (net_kind(netLoc) == 3) { wchar_t hw[24]; u8w(nEnts[c - 1000].h, hw, 24); _snwprintf(nl, 1299, L"mega:%s", hw); nl[1299] = 0; } else net_join(netLoc, nEnts[c - 1000].name, 1, nl, 1300); wcscpy(netLoc, nl); netListed[0] = 0; continue; }
        if (c == 2) { net_media_menu(); return; }
        if (c == 3) { netListed[0] = 0; continue; }
        return;
    }
}
static void net_src_menu(void) {
    HMENU m = CreatePopupMenu(); int cnt = 0;
    for (int i = 0; i < nNets; i++) { if (nets[i].grp != netGrp) continue; cnt++; wchar_t e[200], t[260]; esc_amp(nets[i].name, e, 200); _snwprintf(t, 259, L"%s   %s", nets[i].video ? L"[Vid\u00e9o]" : L"[Audio]", e); t[259] = 0; AppendMenuW(m, MF_STRING | (i == netSrc ? MF_CHECKED : 0), 500 + i, t); }
    if (!cnt) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, netGrp ? L"Aucune source : \u2699 Param\u00e8tres \u2192 R\u00e9seaux" : L"Aucun dossier : \u2699 Param\u00e8tres \u2192 Dossiers");
    int c = run_menu(m, rLang);
    if (c >= 500 && c < 500 + nNets) {
        netSrc = c - 500; if (net_kind(nets[netSrc].url) == 3) wcscpy(netRoot, L"mega:@"); else wcscpy(netRoot, nets[netSrc].url); wcscpy(netLoc, netRoot); netListed[0] = 0;
        wcscpy(netSrcName, nets[netSrc].name); netFolderName[0] = 0; chanTitle[0] = 0; inval(); net_browse();
    }
}

/* ----- onglets "Dossiers" et "Reseaux" de la fenetre de gestion ----- */
static HWND hNetLv[2];
static void netmgr_fill(int g) {
    ListView_DeleteAllItems(hNetLv[g]); int row = 0;
    for (int i = 0; i < nNets; i++) {
        if (nets[i].grp != g) continue;
        LVITEM it; memset(&it, 0, sizeof it); it.mask = LVIF_TEXT | LVIF_PARAM; it.iItem = row; it.pszText = nets[i].name; it.lParam = i; int r = ListView_InsertItem(hNetLv[g], &it);
        int k = net_kind(nets[i].url); wchar_t shown[1100]; wcsncpy(shown, nets[i].url, 1099); shown[1099] = 0;
        if (k == 3) { wchar_t *h = wcschr(shown, L'#'); if (h && h[1] != L'P') wcscpy(h, L"#…"); else if (h) wcscpy(h, L"#P!… (mot de passe)"); }
        ListView_SetItemText(hNetLv[g], r, 1, nets[i].video ? L"Vidéo" : L"Audio");
        ListView_SetItemText(hNetLv[g], r, 2, k == 1 ? L"FTP" : k == 2 ? L"WebDAV" : k == 3 ? L"MEGA" : net_is_unc(nets[i].url) ? L"Partage Windows" : L"Local");
        ListView_SetItemText(hNetLv[g], r, 3, shown); ListView_SetItemText(hNetLv[g], r, 4, nets[i].user);
        row++;
    }
}
static int netmgr_sel(int g) {
    int s = ListView_GetNextItem(hNetLv[g], -1, LVNI_SELECTED); if (s < 0) return -1;
    LVITEM it; memset(&it, 0, sizeof it); it.mask = LVIF_PARAM; it.iItem = s; ListView_GetItem(hNetLv[g], &it); return (int)it.lParam;
}
static int net_edit(NetSrc *n, const wchar_t *startUrl, int isNew, int mega) {   /* nom + adresse + audio/video + identifiants (avec oeil) dans la meme fenetre */
    NetSrc t = *n;
    dlgOwner = hMgr; dlgShowMusic = 1; dlgMusic = !t.video; dlgChkLbl = L"Contenu audio (musique)  \u2014  d\u00e9coch\u00e9 : vid\u00e9o";
    dlgCreds = 1; wcscpy(dlgPreUser, mega ? L"" : t.user); wcscpy(dlgPrePass, t.pass);
    if (mega) { dlgUserLbl = L"Cl\u00e9 de chiffrement (si absente du lien)"; dlgPassLbl = L"Mot de passe (lien #P! prot\u00e9g\u00e9)"; }
    wcscpy(dlgPreName, t.name); wcsncpy(dlgPreUrl, startUrl ? startUrl : t.url, 1099);
    int ok = ask_entry(isNew ? (mega ? L"Ajouter un lien MEGA" : L"Ajouter une source") : L"Modifier la source", L"Nom de la source",
                       mega ? L"Lien MEGA :  direct (\u2026#cl\u00e9)  \u2022  prot\u00e9g\u00e9 (#P!\u2026)  \u2022  sans cl\u00e9 (cl\u00e9 ci-dessous)" : L"Adresse :  dossier, \\\\serveur\\partage, ftp://h\u00f4te/dossier, https://h\u00f4te/webdav/", L"", L"Enregistrer");
    dlgOwner = NULL; if (!ok) { SecureZeroMemory(dlgPass, sizeof dlgPass); return 0; }
    wcsncpy(t.name, dlgName, 95); t.name[95] = 0; wcsncpy(t.url, dlgUrl, 1099); t.url[1099] = 0; t.video = !dlgMusic;
    wcsncpy(t.user, trim(dlgUser), 127); t.user[127] = 0; wcsncpy(t.pass, dlgPass, 127); t.pass[127] = 0; SecureZeroMemory(dlgPass, sizeof dlgPass);
    wchar_t *nm = trim(t.name); if (nm != t.name) memmove(t.name, nm, (wcslen(nm) + 1) * sizeof(wchar_t));
    { wchar_t eu[128], ep[128]; wcscpy(eu, t.user); wcscpy(ep, t.pass); net_norm(&t); if (t.user[0] == 0 && eu[0]) wcscpy(t.user, eu); if (t.pass[0] == 0 && ep[0]) wcscpy(t.pass, ep); }   /* net_norm peut extraire user:pass de l'URL ; sinon on garde les champs saisis */
    if (!t.name[0] || !t.url[0]) { MessageBoxW(hMgr, L"Le nom et l'adresse sont obligatoires.", L"R\u00e9seaux", MB_ICONINFORMATION); return 0; }
    if (net_kind(t.url) == 3) {
        wchar_t mk[128]; wcscpy(mk, dlgUser); { wchar_t *q = trim(mk); wchar_t *c = q; while (*c == L'#' || *c == L'!' || *c == L' ') c++; memmove(mk, c, (wcslen(c) + 1) * sizeof(wchar_t)); }
        t.user[0] = 0; char u8[1300]; MLink L; w8(t.url, u8, sizeof u8);
        if (!mg_parse_link(u8, &L) && mk[0]) {                        /* lien sans cle : on y ajoute la cle de chiffrement saisie a part */
            char k8[200], v[1500]; w8(mk, k8, sizeof k8); int okv = 0;
            const char *sep[2] = { "#", "!" };
            for (int i = 0; i < 2 && !okv; i++) { _snprintf(v, sizeof v - 1, "%s%s%s", u8, sep[i], k8); v[sizeof v - 1] = 0; if (mg_parse_link(v, &L)) okv = 1; if (okv) { wchar_t w[1300]; MultiByteToWideChar(CP_UTF8, 0, v, -1, w, 1300); wcsncpy(t.url, w, 1099); t.url[1099] = 0; } }
            if (!okv) { MessageBoxW(hMgr, L"La cl\u00e9 de chiffrement ne correspond pas \u00e0 ce lien (cl\u00e9 de dossier : 22 caract\u00e8res, de fichier : 43).", L"MEGA", MB_ICONINFORMATION); return 0; }
        } else if (!mg_parse_link(u8, &L)) { MessageBoxW(hMgr, L"Lien MEGA invalide ou incomplet : il doit contenir la cl\u00e9 de d\u00e9chiffrement (apr\u00e8s le #).", L"MEGA", MB_ICONINFORMATION); return 0; }
        if (!L.needPass) t.pass[0] = 0; else if (!t.pass[0]) mega_ask_pass(&t);
    } else if (!(net_kind(t.url) || net_is_unc(t.url))) { t.user[0] = 0; t.pass[0] = 0; }
    *n = t; return 1;
}
static void netmgr_do(int g, int k) {                                  /* k : 0 ajouter dossier/reseau, 1 ajouter MEGA, 2 modifier, 3 supprimer, 4 tester */
    if (k == 0 || k == 1) {
        if (nNets >= 64) return;
        NetSrc n; memset(&n, 0, sizeof n); n.grp = g; wchar_t pick[MAX_PATH] = L"";
        if (k == 0 && g == 0) {
            CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
            BROWSEINFOW bi; memset(&bi, 0, sizeof bi); bi.hwndOwner = hMgr; bi.lpszTitle = L"Choisissez le dossier à ajouter"; bi.ulFlags = BIF_RETURNONLYFSDIRS | BIF_NEWDIALOGSTYLE;
            LPITEMIDLIST pl = SHBrowseForFolderW(&bi); if (!pl) return; SHGetPathFromIDListW(pl, pick); CoTaskMemFree(pl);
            const wchar_t *b = wcsrchr(pick, L'\\'); wcsncpy(n.name, b && b[1] ? b + 1 : pick, 95);
        }
        if (net_edit(&n, pick[0] ? pick : NULL, 1, k == 1)) { n.grp = g; nets[nNets++] = n; net_save(); netmgr_fill(g); }
    } else if (k == 2) {
        int s = netmgr_sel(g); if (s < 0) return; NetSrc n = nets[s];
        if (net_edit(&n, NULL, 0, net_kind(n.url) == 3)) { nets[s] = n; net_save(); netmgr_fill(g); if (netSrc == s) { netSrc = -1; netSrcName[0] = 0; netFolderName[0] = 0; netListed[0] = 0; } megaT.ok = 0; }
    } else if (k == 3) {
        int s = netmgr_sel(g); if (s < 0) return; wchar_t q[220]; _snwprintf(q, 219, L"Supprimer la source « %s » ?\n(Les fichiers ne sont pas touchés ; les identifiants enregistrés sont effacés.)", nets[s].name); q[219] = 0;
        if (MessageBoxW(hMgr, q, L"Réseaux", MB_YESNO | MB_ICONQUESTION) != IDYES) return;
        for (int i = s; i < nNets - 1; i++) nets[i] = nets[i + 1]; nNets--; memset(&nets[nNets], 0, sizeof nets[0]);
        netSrc = -1; netSrcName[0] = 0; netFolderName[0] = 0; netListed[0] = 0; net_save(); netmgr_fill(g);
    } else if (k == 4) {
        int s = netmgr_sel(g); if (s < 0) return;
        wchar_t root[1100]; if (net_kind(nets[s].url) == 3) wcscpy(root, L"mega:@"); else wcscpy(root, nets[s].url);
        if (net_fetch(&nets[s], root)) {
            int nd = 0, nf = 0; for (int i = 0; i < nEnt; i++) { if (nEnts[i].dir) nd++; else if (net_is_media(nEnts[i].name, nets[s].video)) nf++; }
            wchar_t m[300]; _snwprintf(m, 299, L"Connexion réussie.\n\n%d dossier(s) et %d fichier(s) %s à la racine.", nd, nf, nets[s].video ? L"vidéo" : L"audio"); m[299] = 0;
            if (net_kind(nets[s].url) == 3) {                                   /* diagnostic MEGA : structure reelle de l'arbre */
                char d8[1400]; int o = 0, nde = 0, nfi = 0, nmed = 0; char pk[6][20]; int pc[6] = {0}, np = 0;
                for (int i = 0; i < megaT.cnt; i++) { MNode *x = &megaT.n[i]; if (x->dir) nde++; else { nfi++; wchar_t w[300]; u8w(x->name, w, 300); if (net_is_media(w, nets[s].video)) nmed++; }
                    int j = 0; for (; j < np; j++) if (!strcmp(pk[j], x->p)) { pc[j]++; break; } if (j == np && np < 6) { strncpy(pk[np], x->p, 19); pk[np][19] = 0; pc[np++] = 1; } }
                o += snprintf(d8 + o, sizeof d8 - o, "[MEGA] noeuds=%d dossiers=%d fichiers=%d audio/video=%d  tete=%s lien=%s\nparents :", megaT.cnt, nde, nfi, nmed, megaT.top, megaT.root);
                for (int j = 0; j < np; j++) o += snprintf(d8 + o, sizeof d8 - o, " %s(x%d)", pk[j][0] ? pk[j] : "-", pc[j]);
                o += snprintf(d8 + o, sizeof d8 - o, "\nnon reconnus :"); int shown = 0;
                for (int i = 0; i < megaT.cnt && shown < 5; i++) if (!megaT.n[i].dir) { wchar_t w[300]; u8w(megaT.n[i].name, w, 300); if (!net_is_media(w, nets[s].video)) { o += snprintf(d8 + o, sizeof d8 - o, " [%.40s]", megaT.n[i].name); shown++; } }
                wchar_t dw[1500], m2[1900]; MultiByteToWideChar(CP_UTF8, 0, d8, -1, dw, 1500); _snwprintf(m2, 1899, L"%s\n\n%s", m, dw); m2[1899] = 0; MessageBoxW(hMgr, m2, L"Réseaux", MB_ICONINFORMATION); netListed[0] = 0; netmgr_fill(g); return; }
            MessageBoxW(hMgr, m, L"Réseaux", MB_ICONINFORMATION); netListed[0] = 0; netmgr_fill(g);
        }
    }
}
/* creation des deux listes + boutons (appelee par manage_window) ; ctl[g] recoit les handles pour l'affichage par onglet */
static void sp_lv_style(HWND lv);
static void netmgr_create(HWND par, int ch, int top, HWND ctl[2][16], int cnt[2]) {
    for (int g = 0; g < 2; g++) {
        hNetLv[g] = CreateWindowExW(0, WC_LISTVIEWW, NULL, WS_CHILD | WS_BORDER | WS_TABSTOP | LVS_REPORT | LVS_SINGLESEL | LVS_SHOWSELALWAYS, SP_LX, top, SP_LW, SP_LH, par, (HMENU)(INT_PTR)(210 + g), hInst, NULL);
        sp_lv_style(hNetLv[g]); (void)ch;
        const wchar_t *cols[5] = { L"Nom", L"Contenu", L"Type", L"Adresse", L"Utilisateur" }; int cwid[5] = { S(130), S(62), S(96), 0, S(84) }; cwid[3] = SP_LW - cwid[0] - cwid[1] - cwid[2] - cwid[4] - S(26);
        for (int i = 0; i < 5; i++) { LVCOLUMN c; memset(&c, 0, sizeof c); c.mask = LVCF_TEXT | LVCF_WIDTH; c.pszText = (LPWSTR)cols[i]; c.cx = cwid[i]; ListView_InsertColumn(hNetLv[g], i, &c); }
        ctl[g][cnt[g]++] = hNetLv[g];
        const wchar_t *lab[5] = { g == 0 ? L"Ajouter un dossier…" : L"Ajouter un réseau…", L"Ajouter un lien MEGA…", L"Modifier…", L"Supprimer", L"Tester la connexion" };
        int y = top;
        for (int i = 0; i < 5; i++) { ctl[g][cnt[g]++] = CreateWindowExW(0, L"BUTTON", lab[i], WS_CHILD | WS_TABSTOP | BS_OWNERDRAW, S(686), y, S(160), S(30), par, (HMENU)(INT_PTR)(700 + g * 10 + i), hInst, NULL); y += S(30) + S(i == 1 || i == 3 ? 18 : 6); }
        netmgr_fill(g);
    }
}

/* bouton IPTV : listes IPTV, puis chaines musicales (par leur nom) */
static int musIdx[1000];
static void iptv_menu(void) {
    iptv_init_dir(); load_channels();
    HMENU m = CreatePopupMenu(); int total = 0, nMus = 0, cnt[64]; memset(cnt, 0, sizeof cnt);
    for (int i = 0; i < nChans; i++) { if (is_music(i)) { nMus++; continue; } if (chans[i].file >= 0 && chans[i].file < 64) cnt[chans[i].file]++; }
    for (int f = 0; f < nFiles && f < 64; f++) if (cnt[f]) total++;
    if (total) {
        AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"IPTV");
        AppendMenuW(m, MF_STRING | (selList[0] ? 0 : MF_CHECKED), 8000, L"Toutes les listes");
        for (int f = 0; f < nFiles && f < 64; f++) {
            int n = cnt[f]; if (!n) continue;
            wchar_t base[MAX_PATH], e[MAX_PATH], t[MAX_PATH + 24];
            if (f == 0) wcscpy(base, L"Mes cha\u00eenes"); else { wcscpy(base, fileNames[f]); wchar_t *d = wcsrchr(base, L'.'); if (d) *d = 0; }
            esc_amp(base, e, MAX_PATH); _snwprintf(t, MAX_PATH + 23, L"%s  (%d)", e, n); t[MAX_PATH + 23] = 0;
            AppendMenuW(m, MF_STRING | (!_wcsicmp(selList, fileNames[f]) ? MF_CHECKED : 0), 8100 + f, t);
        }
    }
    if (nMus) {
        if (total) AppendMenuW(m, MF_SEPARATOR, 0, NULL);
        AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"MUSIQUE");
        for (int i = 0, k = 0; i < nChans && k < 1000; i++) if (is_music(i)) {       /* indices independants de la position (les grandes listes IPTV passent avant) */
            wchar_t e[256]; esc_amp(chans[i].name, e, 256); musIdx[k] = i;
            AppendMenuW(m, MF_STRING | (playing && !wcscmp(chanTitle, chans[i].name) ? MF_CHECKED : 0), 10000 + k, e); k++;
        }
    }
    if (!total && !nMus) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune liste IPTV");
    { net_load();                                                          /* sources locales / reseau : memes sections que IPTV et MUSIQUE */
      static const wchar_t *hd[4] = { L"LOCAL AUDIO", L"LOCAL VID\u00c9O", L"R\u00c9SEAUX AUDIO", L"R\u00c9SEAUX VID\u00c9O" };
      int shown = 0;
      for (int sec = 0; sec < 4; sec++) {
          int grp = sec / 2, vid = sec % 2, any = 0;
          for (int i = 0; i < nNets; i++) if (nets[i].grp == grp && !!nets[i].video == vid) any = 1;
          if (!any) continue;
          AppendMenuW(m, MF_SEPARATOR, 0, NULL); AppendMenuW(m, MF_STRING | MF_GRAYED, 0, hd[sec]); shown = 1;
          for (int i = 0; i < nNets && i < 64; i++) if (nets[i].grp == grp && !!nets[i].video == vid) {
              wchar_t e[200]; esc_amp(nets[i].name, e, 200);
              AppendMenuW(m, MF_STRING | (NETMODE() && i == netSrc && netGrp == grp ? MF_CHECKED : 0), 12000 + i, e); }
      }
      if (!shown) { AppendMenuW(m, MF_SEPARATOR, 0, NULL); AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucun dossier ni r\u00e9seau d\u00e9fini"); } }
    int c = run_menu(m, rIptv);
    if (c >= 12000 && c < 12064 && c - 12000 < nNets) {                      /* source choisie directement dans le menu */
        int i = c - 12000; netGrp = nets[i].grp == 0 ? 0 : 1; wcscpy(selList, netGrp ? L"@RESEAUX" : L"@DOSSIERS"); selLang[0] = 0; selCat[0] = 0; save_sel();
        netSrc = i; if (net_kind(nets[i].url) == 3) wcscpy(netRoot, L"mega:@"); else wcscpy(netRoot, nets[i].url); wcscpy(netLoc, netRoot); netListed[0] = 0;
        wcscpy(netSrcName, nets[i].name); netFolderName[0] = 0; chanTitle[0] = 0; inval(); net_browse();
        return;
    }
    if (c >= 10000 && c < 11000) { int i = musIdx[c - 10000]; if (i >= 0 && i < nChans) { play_channel(i); inval(); } return; }
    if (c == 8000 || (c >= 8100 && c < 8100 + nFiles)) {
        if (c == 8000) selList[0] = 0; else wcscpy(selList, fileNames[c - 8100]);
        selLang[0] = 0; selCat[0] = 0; build_cats(); save_sel(); inval();
        if (nLangs > 1) lang_menu(); else cat_menu();      /* enchaine sur le choix suivant */
    }
}

/* persistance de la selection (langue / categorie) */
static void sel_path(wchar_t *p) { _snwprintf(p, MAX_PATH - 1, L"%s\\selection.txt", iptvDir); p[MAX_PATH - 1] = 0; }
static void save_sel(void) {
    wchar_t sp[MAX_PATH]; sel_path(sp); char l[200], c[300], li[300], out[900];
    w8(selLang, l, sizeof l); w8(selCat, c, sizeof c); w8(selList, li, sizeof li);
    int n = snprintf(out, sizeof out, "%s\r\n%s\r\n%s\r\n", l, c, li);
    HANDLE h = CreateFileW(sp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, 0, NULL);
    if (h != INVALID_HANDLE_VALUE) { DWORD w; WriteFile(h, out, n, &w, NULL); CloseHandle(h); }
}
static void load_sel(void) {
    wchar_t sp[MAX_PATH]; sel_path(sp); char *t = read_all(sp); if (!t) return;
    char *ln[3] = { t, NULL, NULL }; char *p = t;
    for (int k = 0; k < 3; k++) {
        ln[k] = p; char *e = strchr(p, '\n'); if (e) { *e = 0; p = e + 1; } else p += strlen(p);
        size_t l = strlen(ln[k]); while (l && ln[k][l - 1] == '\r') ln[k][--l] = 0;
    }
    u8w(ln[0], selLang, 48); u8w(ln[1], selCat, 96); u8w(ln[2], selList, MAX_PATH); free(t);
}

/* selecteur de langue */
static void lang_menu(void) {
    iptv_init_dir(); load_channels();
    HMENU m = CreatePopupMenu();
    AppendMenuW(m, MF_STRING | (selLang[0] ? 0 : MF_CHECKED), 7000, L"Toutes les langues");
    AppendMenuW(m, MF_SEPARATOR, 0, NULL);
    for (int k = 0; k < nLangs; k++) {
        int n = 0; for (int i = 0; i < nChans; i++) if (in_list(i) && !wcscmp(chans[i].lang, langs[k])) n++;
        wchar_t e[100], t[140]; esc_amp(langs[k], e, 100); _snwprintf(t, 139, L"%s  (%d)", e, n); t[139] = 0;
        AppendMenuW(m, MF_STRING | (!wcscmp(selLang, langs[k]) ? MF_CHECKED : 0), 7001 + k, t);
    }
    if (!nLangs) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune langue (ajoutez ou importez des chaînes)");
    int c = run_menu(m, rLang);
    if (c == 7000 || (c >= 7001 && c < 7001 + nLangs)) {
        if (c == 7000) selLang[0] = 0; else wcscpy(selLang, langs[c - 7001]);
        selCat[0] = 0; build_cats(); save_sel(); inval();
        cat_menu();                                   /* enchaine sur les categories de cette langue */
    }
}

/* selecteur de categorie */
static void cat_menu(void) {
    iptv_init_dir(); load_channels();
    HMENU m = CreatePopupMenu();
    AppendMenuW(m, MF_STRING | (selCat[0] ? 0 : MF_CHECKED), 6000, L"Toutes les catégories");
    AppendMenuW(m, MF_SEPARATOR, 0, NULL);
    for (int k = 0; k < nCats; k++) {
        int n = 0; for (int i = 0; i < nChans; i++) if (in_lang(i) && !wcscmp(chans[i].group, cats[k])) n++;
        wchar_t e[200], t[240]; esc_amp(cats[k], e, 200); _snwprintf(t, 239, L"%s  (%d)", e, n); t[239] = 0;
        AppendMenuW(m, MF_STRING | (!wcscmp(selCat, cats[k]) ? MF_CHECKED : 0), 6001 + k, t);
    }
    if (!nCats) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune catégorie (ajoutez ou importez des chaînes)");
    int c = run_menu(m, rCat);
    if (c == 6000) selCat[0] = 0;
    else if (c >= 6001 && c < 6001 + nCats) wcscpy(selCat, cats[c - 6001]);
    save_sel(); inval();
    if (c >= 6000 && c < 6001 + nCats) chan_menu();   /* enchaine sur la liste des cha\u00eenes de cette cat\u00e9gorie */
}

/* selecteur de chaine (de la categorie choisie ; par lettre si la liste est longue) */
static void chan_menu(void) {
    iptv_init_dir(); load_channels();
    HMENU m = CreatePopupMenu(); char *cur = p_get_property_string(mpv, "path"); int n = 0;
    for (int i = 0; i < nChans; i++) if (in_lang(i) && (!selCat[0] || !wcscmp(chans[i].group, selCat))) n++;
    if (!n) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune chaîne dans cette catégorie");
    else if (n <= 80) { for (int i = 0; i < nChans; i++) if (in_lang(i) && (!selCat[0] || !wcscmp(chans[i].group, selCat))) add_item(m, i, cur); }
    else {
        for (int b = 0; b <= 26; b++) {
            HMENU sm = CreatePopupMenu(); int cnt = 0;
            for (int i = 0; i < nChans; i++) {
                if (!in_lang(i) || (selCat[0] && wcscmp(chans[i].group, selCat))) continue;
                wchar_t ch = towupper(chans[i].name[0]); int idx = (ch >= L'A' && ch <= L'Z') ? ch - L'A' : 26;
                if (idx == b) { add_item(sm, i, cur); cnt++; }
            }
            if (cnt) { wchar_t t[32]; if (b < 26) _snwprintf(t, 31, L"%c  (%d)", L'A' + b, cnt); else _snwprintf(t, 31, L"#  (%d)", cnt);
                       t[31] = 0; AppendMenuW(m, MF_POPUP, (UINT_PTR)sm, t); }
            else DestroyMenu(sm);
        }
    }
    if (cur) p_free(cur);
    iptv_exec(run_menu(m, rChan));
}


/* ================= fenetre de gestion IPTV ================= */
enum { M_ADDC = 301, M_ADDP, M_IMP, M_EDIT, M_REPL, M_REF, M_DEL, M_EXP, M_IMPZ, M_DIR };
static HWND hLv, mgrBtn[12];
static volatile int rowState[1024];       /* 0 = test en cours, 1 = en ligne, 2 = hors ligne, 3 = non testable */
static volatile LONG mgrGen;
#define WM_MGR_STATE (WM_APP + 20)
typedef struct { int n, gen; int kind[256]; char url[256][1100]; } CheckSet;
static int check_url(const char *url) {
    HINTERNET ses = InternetOpenA("VLC/3.0.20 LibVLC/3.0.20", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0); if (!ses) return 2;
    DWORD to = 6000; InternetSetOptionA(ses, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionA(ses, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
    HINTERNET u = InternetOpenUrlA(ses, url, NULL, 0, INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE | INTERNET_FLAG_NO_UI, 0);
    int st = 2;
    if (u) { DWORD code = 0, len = sizeof code; if (HttpQueryInfoA(u, HTTP_QUERY_STATUS_CODE | HTTP_QUERY_FLAG_NUMBER, &code, &len, NULL) && code >= 200 && code < 400) st = 1; InternetCloseHandle(u); }
    InternetCloseHandle(ses); return st;
}
static DWORD WINAPI check_thread(LPVOID a) {
    CheckSet *c = (CheckSet *)a; HWND h = hMgr;
    for (int k = 0; k < c->n; k++) {
        if (c->kind[k] != 1) continue;
        int st = check_url(c->url[k]);
        if (c->gen != mgrGen || !IsWindow(h)) break;
        PostMessage(h, WM_MGR_STATE, k, st);
    }
    free(c); return 0;
}
static int mgrDone;
static wchar_t mgrFiles[64][MAX_PATH];

static int get_source(const wchar_t *file, wchar_t *out, int cap) {
    out[0] = 0; wchar_t sp[MAX_PATH]; _snwprintf(sp, MAX_PATH - 1, L"%s\\sources.txt", iptvDir); sp[MAX_PATH - 1] = 0;
    char *t = read_all(sp); if (!t) return 0;
    char f8[320]; w8(file, f8, 300); strcat(f8, "|"); size_t fl = strlen(f8); char *p = t; int found = 0;
    while (*p) {
        char *e = strchr(p, '\n'); size_t len = e ? (size_t)(e - p) : strlen(p);
        char line[1300]; if (len > 1299) len = 1299; memcpy(line, p, len); line[len] = 0;
        while (len && line[len - 1] == '\r') line[--len] = 0;
        p = e ? e + 1 : p + strlen(p);
        if (!strncmp(line, f8, fl)) { u8w(line + fl, out, cap); found = 1; break; }
    }
    free(t); return found;
}

static void mgr_fill(void) {
    load_channels(); ListView_DeleteAllItems(hLv);
    int row = 0; LONG gen = InterlockedIncrement(&mgrGen);
    CheckSet *cs = (CheckSet *)calloc(1, sizeof(CheckSet)); cs->gen = (int)gen;
    for (int i = 0; i < 1024; i++) rowState[i] = 0;
    for (int i = 0; i < nChans; i++) if (chans[i].file == 0 && row < 256) {
        LVITEM it; memset(&it, 0, sizeof it); it.mask = LVIF_TEXT | LVIF_PARAM; it.iItem = row; it.pszText = chans[i].name; it.lParam = i;
        int r = ListView_InsertItem(hLv, &it);
        wchar_t u[1100]; u8w(chans[i].url, u, 1100);
        ListView_SetItemText(hLv, r, 1, L"Chaîne"); ListView_SetItemText(hLv, r, 2, L"1"); ListView_SetItemText(hLv, r, 3, u);
        if (!strncmp(chans[i].url, "http://", 7) || !strncmp(chans[i].url, "https://", 8)) { cs->kind[row] = 1; strncpy(cs->url[row], chans[i].url, 1099); } else rowState[row] = 3;
        row++;
    }
    for (int f = 1; f < nFiles && row < 256; f++) {
        wcscpy(mgrFiles[f], fileNames[f]);
        wchar_t base[MAX_PATH]; wcscpy(base, fileNames[f]); wchar_t *d = wcsrchr(base, L'.'); if (d) *d = 0;
        int n = 0; for (int i = 0; i < nChans; i++) if (chans[i].file == f) n++;
        wchar_t cnt[16], src[1100]; _snwprintf(cnt, 15, L"%d", n); cnt[15] = 0;
        int remote = get_source(fileNames[f], src, 1100); if (!remote) wcscpy(src, L"Fichier local");
        LVITEM it; memset(&it, 0, sizeof it); it.mask = LVIF_TEXT | LVIF_PARAM; it.iItem = row; it.pszText = base; it.lParam = 100000 + f;
        int r = ListView_InsertItem(hLv, &it);
        ListView_SetItemText(hLv, r, 1, L"Playlist"); ListView_SetItemText(hLv, r, 2, cnt); ListView_SetItemText(hLv, r, 3, src);
        if (remote) { cs->kind[row] = 1; w8(src, cs->url[row], 1100); } else rowState[row] = n ? 1 : 2;
        row++;
    }
    cs->n = row;
    if (row) CloseHandle(CreateThread(NULL, 0, check_thread, cs, 0, NULL)); else free(cs);
}

static int mgr_get(int *pl, int *idx) {
    int s = ListView_GetNextItem(hLv, -1, LVNI_SELECTED); if (s < 0) return 0;
    LVITEM it; memset(&it, 0, sizeof it); it.mask = LVIF_PARAM; it.iItem = s; ListView_GetItem(hLv, &it);
    if (it.lParam >= 100000) { *pl = 1; *idx = (int)it.lParam - 100000; } else { *pl = 0; *idx = (int)it.lParam; }
    return 1;
}

static void mgr_buttons(void) {
    int pl = 0, idx = 0, sel = mgr_get(&pl, &idx);
    EnableWindow(mgrBtn[M_EDIT - 301], sel); EnableWindow(mgrBtn[M_DEL - 301], sel); EnableWindow(mgrBtn[M_REPL - 301], sel && pl);
    for (int i = 0; i < 10; i++) InvalidateRect(mgrBtn[i], NULL, FALSE);
}

static wchar_t *trim(wchar_t *u) { while (*u == L' ') u++; size_t l = wcslen(u); while (l && u[l - 1] == L' ') u[--l] = 0; return u; }
static void dest_path(const wchar_t *file, wchar_t *d) { _snwprintf(d, MAX_PATH - 1, L"%s\\%s", iptvDir, file); d[MAX_PATH - 1] = 0; }

static void act_add_channel(void) {
    dlgOwner = hMgr;
    if (ask_channel()) {
        wchar_t *u = trim(dlgUrl); char u8[1100]; w8(u, u8, sizeof u8);
        if (*u && is_playlist_url(u8)) { if (!dlgName[0]) wcsncpy(dlgName, L"playlist", 120); add_playlist(dlgName, u); }
        else if (*u) {
            load_channels();
            if (ensure_cap()) {
                if (!dlgName[0]) wcsncpy(dlgName, u, 120);
                Chan *n = &chans[nChans]; memset(n, 0, sizeof *n); wcsncpy(n->name, dlgName, 127); w8(u, n->url, 1024); n->file = 0; if (dlgMusic) wcscpy(n->group, GRP_MUSIC);
                nChans++; save_own(-1);
            }
        }
    }
    dlgOwner = NULL;
}
static void act_add_playlist(void) {
    dlgOwner = hMgr;
    if (ask_playlist()) { wchar_t *u = trim(dlgUrl); if (*u) { if (!dlgName[0]) wcsncpy(dlgName, L"playlist", 120); add_playlist(dlgName, u); } }
    dlgOwner = NULL;
}
static void act_import(void) {
    wchar_t buf[MAX_PATH] = L""; OPENFILENAMEW o; memset(&o, 0, sizeof o);
    o.lStructSize = sizeof o; o.hwndOwner = hMgr; o.lpstrFile = buf; o.nMaxFile = MAX_PATH;
    o.lpstrFilter = L"Playlists\0*.m3u;*.m3u8;*.txt\0Tous les fichiers\0*.*\0"; o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_EXPLORER;
    if (!GetOpenFileNameW(&o)) return;
    wchar_t *b = wcsrchr(buf, L'\\'); b = b ? b + 1 : buf; wchar_t dst[MAX_PATH]; dest_path(b, dst);
    if (!CopyFileW(buf, dst, FALSE)) MessageBoxW(hMgr, L"Import impossible.", L"IPTV", MB_ICONERROR);
}
static void act_edit(void) {
    int pl, idx; if (!mgr_get(&pl, &idx)) return;
    dlgOwner = hMgr;
    if (!pl) {
        wcscpy(dlgPreName, chans[idx].name); u8w(chans[idx].url, dlgPreUrl, 1100);
        int wasMus = is_music(idx); dlgShowMusic = 1; dlgMusic = wasMus;
        if (ask_entry(L"Modifier la chaîne", L"Nom de la chaîne", L"Adresse du flux", L"Enregistré dans iptv\\mes_chaines.m3u.", L"Enregistrer")) {
            wchar_t *u = trim(dlgUrl);
            if (*u) { wcsncpy(chans[idx].name, dlgName[0] ? dlgName : u, 127); chans[idx].name[127] = 0; w8(u, chans[idx].url, 1024);
                  if (dlgMusic) wcscpy(chans[idx].group, GRP_MUSIC); else if (wasMus) wcscpy(chans[idx].group, L"TV"); save_own(-1); }
        }
    } else {
        wchar_t file[MAX_PATH], base[MAX_PATH], src[1100]; wcscpy(file, mgrFiles[idx]); wcscpy(base, file);
        wchar_t *d = wcsrchr(base, L'.'); if (d) *d = 0; get_source(file, src, 1100);
        wcscpy(dlgPreName, base); wcscpy(dlgPreUrl, src);
        if (ask_entry(L"Modifier la playlist", L"Nom de la playlist", L"Adresse de la playlist  (vide = playlist locale)",
                      L"Renommer la playlist et/ou changer son adresse source.", L"Enregistrer")) {
            wchar_t nf[160]; safe_name(dlgName[0] ? dlgName : base, nf);
            if (_wcsicmp(nf, file)) {
                wchar_t a[MAX_PATH], b[MAX_PATH]; dest_path(file, a); dest_path(nf, b);
                if (MoveFileExW(a, b, 0)) { sources_rewrite(file, NULL, NULL); wcscpy(file, nf); }
                else MessageBoxW(hMgr, L"Renommage impossible (ce nom existe déjà ?).", L"IPTV", MB_ICONERROR);
            }
            wchar_t *u = trim(dlgUrl);
            if (*u) {
                if (wcscmp(u, src)) {
                    wchar_t dst[MAX_PATH]; dest_path(file, dst); HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT));
                    int ok = download_playlist(u, dst); SetCursor(old);
                    if (ok) sources_rewrite(NULL, file, u); else MessageBoxW(hMgr, L"Téléchargement impossible : l'ancienne adresse est conservée.", L"IPTV", MB_ICONERROR);
                } else sources_rewrite(NULL, file, u);
            } else sources_rewrite(file, NULL, NULL);
        }
    }
    dlgOwner = NULL;
}
static void act_replace(void) {
    int pl, idx; if (!mgr_get(&pl, &idx) || !pl) return;
    wchar_t file[MAX_PATH], base[MAX_PATH], dst[MAX_PATH]; wcscpy(file, mgrFiles[idx]); wcscpy(base, file);
    wchar_t *d = wcsrchr(base, L'.'); if (d) *d = 0; dest_path(file, dst);
    wchar_t q[400]; _snwprintf(q, 399, L"Remplacer le contenu de « %s » :\n\nOui = depuis une adresse (URL)\nNon = depuis un fichier", base); q[399] = 0;
    int r = MessageBoxW(hMgr, q, L"Remplacer la playlist", MB_YESNOCANCEL | MB_ICONQUESTION);
    if (r == IDYES) {
        dlgOwner = hMgr; wcscpy(dlgPreName, base); dlgNameRO = 1;
        if (ask_entry(L"Remplacer la playlist", L"Playlist à remplacer", L"Nouvelle adresse de la playlist  (.m3u ou .m3u8)",
                      L"Son contenu est remplacé par celui de cette adresse.", L"Remplacer")) {
            wchar_t *u = trim(dlgUrl);
            if (*u) {
                HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); int ok = download_playlist(u, dst); SetCursor(old);
                if (ok) sources_rewrite(NULL, file, u); else MessageBoxW(hMgr, L"Téléchargement impossible : la playlist n'a pas été modifiée.", L"IPTV", MB_ICONERROR);
            }
        }
        dlgOwner = NULL;
    } else if (r == IDNO) {
        wchar_t buf[MAX_PATH] = L""; OPENFILENAMEW o; memset(&o, 0, sizeof o);
        o.lStructSize = sizeof o; o.hwndOwner = hMgr; o.lpstrFile = buf; o.nMaxFile = MAX_PATH;
        o.lpstrFilter = L"Playlists\0*.m3u;*.m3u8;*.txt\0Tous les fichiers\0*.*\0"; o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_EXPLORER;
        if (GetOpenFileNameW(&o)) { if (CopyFileW(buf, dst, FALSE)) sources_rewrite(file, NULL, NULL); else MessageBoxW(hMgr, L"Remplacement impossible.", L"IPTV", MB_ICONERROR); }
    }
}
static void act_refresh(void) {
    int pl = 0, idx = 0, sel = mgr_get(&pl, &idx); wchar_t msg[200];
    HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT));
    if (sel && pl) {
        wchar_t src[1100], dst[MAX_PATH]; get_source(mgrFiles[idx], src, 1100); dest_path(mgrFiles[idx], dst);
        if (!src[0]) { SetCursor(old); MessageBoxW(hMgr, L"Playlist locale : pas d'adresse source à actualiser.\nUtilisez « Remplacer… ».", L"IPTV", MB_ICONINFORMATION); return; }
        int ok = download_playlist(src, dst); SetCursor(old);
        MessageBoxW(hMgr, ok ? L"Playlist actualisée." : L"Actualisation impossible.", L"IPTV", ok ? MB_ICONINFORMATION : MB_ICONERROR);
    } else {
        int ok = refresh_sources(); SetCursor(old);
        _snwprintf(msg, 199, L"%d playlist(s) actualisée(s).", ok); msg[199] = 0; MessageBoxW(hMgr, msg, L"IPTV", MB_ICONINFORMATION);
    }
}
static void act_delete(void) {
    int pl, idx; if (!mgr_get(&pl, &idx)) return; wchar_t q[400];
    if (!pl) {
        _snwprintf(q, 399, L"Supprimer la chaîne « %s » ?", chans[idx].name); q[399] = 0;
        if (MessageBoxW(hMgr, q, L"IPTV", MB_YESNO | MB_ICONQUESTION) == IDYES) save_own(idx);
    } else {
        _snwprintf(q, 399, L"Supprimer la playlist « %s » ?", mgrFiles[idx]); q[399] = 0;
        if (MessageBoxW(hMgr, q, L"IPTV", MB_YESNO | MB_ICONQUESTION) == IDYES) {
            wchar_t p[MAX_PATH]; dest_path(mgrFiles[idx], p); DeleteFileW(p); sources_rewrite(mgrFiles[idx], NULL, NULL);
        }
    }
}


/* ----- export / import de la liste (zip, via tar.exe fourni avec Windows) ----- */
static int run_tar(const wchar_t *args) {
    wchar_t sys[MAX_PATH], cmdl[9000]; GetSystemDirectoryW(sys, MAX_PATH);
    _snwprintf(cmdl, 8999, L"\"%s\\tar.exe\" %s", sys, args); cmdl[8999] = 0;
    STARTUPINFOW si; memset(&si, 0, sizeof si); si.cb = sizeof si; PROCESS_INFORMATION pi;
    if (!CreateProcessW(NULL, cmdl, NULL, NULL, FALSE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) return -1;
    WaitForSingleObject(pi.hProcess, 90000); DWORD ec = 1; GetExitCodeProcess(pi.hProcess, &ec);
    CloseHandle(pi.hThread); CloseHandle(pi.hProcess); return (int)ec;
}
static void rm_tree(const wchar_t *dir) {
    wchar_t pat[MAX_PATH]; _snwprintf(pat, MAX_PATH - 1, L"%s\\*", dir); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd);
    if (h != INVALID_HANDLE_VALUE) {
        do { if (!wcscmp(fd.cFileName, L".") || !wcscmp(fd.cFileName, L"..")) continue;
             wchar_t f[MAX_PATH]; _snwprintf(f, MAX_PATH - 1, L"%s\\%s", dir, fd.cFileName); f[MAX_PATH - 1] = 0;
             if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) rm_tree(f); else DeleteFileW(f);
        } while (FindNextFileW(h, &fd));
        FindClose(h);
    }
    RemoveDirectoryW(dir);
}
static int is_m3u_name(const wchar_t *n) { const wchar_t *e = wcsrchr(n, L'.'); return e && (!_wcsicmp(e, L".m3u") || !_wcsicmp(e, L".m3u8")); }
static int safe_file_name(const wchar_t *n) { return n[0] && !wcspbrk(n, L"\\/:*?\"<>|") && is_m3u_name(n); }

/* dossier "archive" (a cote de l'exe) : un zip horodate de la liste IPTV a chaque fermeture de la fenetre de gestion */
static void archive_dir(wchar_t *d) { GetModuleFileNameW(NULL, d, MAX_PATH); wchar_t *p = wcsrchr(d, L'\\'); if (p) *p = 0; wcscat(d, L"\\archive"); }
/* zippe les playlists (.m3u/.m3u8) + sources.txt du dossier iptv. Retour : nombre de fichiers, 0 = rien, -1 = echec tar */
static int expNets;
#define NETEXP L"reseaux_export.txt"
/* liste des sources Dossiers / Reseaux (audio + video) : sans mots de passe (chiffres DPAPI, non transferables, et a ne pas diffuser) */
static int net_export_file(const wchar_t *path) {
    net_load(); if (!nNets) return 0;
    HANDLE h = CreateFileW(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL); if (h == INVALID_HANDLE_VALUE) return 0;
    DWORD w; WriteFile(h, "#LAVNET1\r\n", 10, &w, NULL);
    for (int i = 0; i < nNets; i++) {
        char n[300], u[3300], us[400], line[4200]; w8(nets[i].name, n, sizeof n); w8(nets[i].url, u, sizeof u); w8(nets[i].user, us, sizeof us);
        for (char *c = n; *c; c++) if (*c == '\t' || *c == '\r' || *c == '\n') *c = ' ';
        int l = snprintf(line, sizeof line, "%s\t%c\t%s\t%s\t\t%d\t%d\r\n", n, nets[i].video ? 'V' : 'A', u, us, nets[i].insecure, nets[i].grp); WriteFile(h, line, l, &w, NULL);
    }
    CloseHandle(h); return nNets;
}
static int export_zip(const wchar_t *out) {
    wchar_t args[8000], pat[MAX_PATH], netf[MAX_PATH], tmpd[MAX_PATH]; int n = 0, nn = 0;
    GetTempPathW(MAX_PATH, tmpd); { size_t tl = wcslen(tmpd); if (tl && tmpd[tl - 1] == L'\\') tmpd[tl - 1] = 0; }   /* pas de "\" final avant le guillemet */
    _snwprintf(netf, MAX_PATH - 1, L"%s\\%s", tmpd, NETEXP); netf[MAX_PATH - 1] = 0;
    _snwprintf(args, 7999, L"-a -c -f \"%s\" -C \"%s\"", out, iptvDir); args[7999] = 0;
    _snwprintf(pat, MAX_PATH - 1, L"%s\\*", iptvDir); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd);
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
            if (is_m3u_name(fd.cFileName) || !_wcsicmp(fd.cFileName, L"sources.txt")) {
                size_t l = wcslen(args); if (l + wcslen(fd.cFileName) + 4 < 7900) { wcscat(args, L" \""); wcscat(args, fd.cFileName); wcscat(args, L"\""); n++; }
            }
        } while (FindNextFileW(h, &fd));
        FindClose(h);
    }
    nn = net_export_file(netf);
    if (nn) { size_t l = wcslen(args); _snwprintf(args + l, 7999 - l, L" -C \"%s\" \"%s\"", tmpd, NETEXP); args[7999] = 0; }
    if (!n && !nn) return 0;
    DeleteFileW(out);
    HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); int ec = run_tar(args); SetCursor(old);
    if (nn) DeleteFileW(netf);
    if (ec != 0) { DeleteFileW(out); return -1; }
    expNets = nn; return n + nn;
}
static void archive_auto(void) {                                           /* iptv_AAAAMMJJ_HHMMSS.zip dans archive\ */
    wchar_t dir[MAX_PATH], out[MAX_PATH]; archive_dir(dir); CreateDirectoryW(dir, NULL);
    SYSTEMTIME st; GetLocalTime(&st);
    _snwprintf(out, MAX_PATH - 1, L"%s\\iptv_%04d%02d%02d_%02d%02d%02d.zip", dir, st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond); out[MAX_PATH - 1] = 0;
    export_zip(out);
}
static void act_export(void) {
    wchar_t out[MAX_PATH] = L"iptv_export.zip", ad[MAX_PATH]; archive_dir(ad); CreateDirectoryW(ad, NULL);
    OPENFILENAMEW o; memset(&o, 0, sizeof o);
    o.lStructSize = sizeof o; o.hwndOwner = hMgr; o.lpstrFile = out; o.nMaxFile = MAX_PATH; o.lpstrDefExt = L"zip"; o.lpstrInitialDir = ad;
    o.lpstrFilter = L"Archive ZIP\0*.zip\0"; o.Flags = OFN_OVERWRITEPROMPT | OFN_PATHMUSTEXIST | OFN_EXPLORER;
    if (!GetSaveFileNameW(&o)) return;
    int n = export_zip(out);
    if (n == 0) MessageBoxW(hMgr, L"Rien à exporter : aucune playlist IPTV ni source Dossiers/Réseaux.", L"IPTV", MB_ICONINFORMATION);
    else if (n > 0) { wchar_t m[360]; _snwprintf(m, 359, L"Export terminé : %d playlist(s) IPTV / musique, %d source(s) Dossiers et Réseaux (audio et vidéo).%s", n - expNets, expNets, expNets ? L"\n\nLes mots de passe ne sont pas exportés : ils seront redemandés à la première connexion." : L""); m[359] = 0; MessageBoxW(hMgr, m, L"Iptv/NetWork", MB_ICONINFORMATION); }
    else MessageBoxW(hMgr, L"Export impossible (tar.exe de Windows requis : Windows 10 ou plus récent).", L"IPTV", MB_ICONERROR);
}

static int impCount, impNets;
static void import_walk(const wchar_t *dir) {
    wchar_t pat[MAX_PATH]; _snwprintf(pat, MAX_PATH - 1, L"%s\\*", dir); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd); if (h == INVALID_HANDLE_VALUE) return;
    do {
        if (!wcscmp(fd.cFileName, L".") || !wcscmp(fd.cFileName, L"..")) continue;
        wchar_t full[MAX_PATH]; _snwprintf(full, MAX_PATH - 1, L"%s\\%s", dir, fd.cFileName); full[MAX_PATH - 1] = 0;
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) { import_walk(full); continue; }
        if (!_wcsicmp(fd.cFileName, NETEXP)) {                                  /* sources Dossiers / Reseaux : fusion sans doublons */
            char *t = read_all(full); if (!t) continue; net_load(); int added = 0; char *s = t;
            while (*s) {
                char *e = strchr(s, '\n'); if (e) *e = 0;
                size_t l = strlen(s); while (l && s[l - 1] == '\r') s[--l] = 0;
                char *f[7] = { s, "", "", "", "", "", "" }; int k = 1; char *q = s;
                while (k < 7 && (q = strchr(q, '\t'))) { *q++ = 0; f[k++] = q; }
                if (s[0] != '#' && k >= 3 && f[0][0] && nNets < 64) {
                    NetSrc nn; memset(&nn, 0, sizeof nn);
                    u8w(f[0], nn.name, 96); nn.video = f[1][0] == 'V'; u8w(f[2], nn.url, 1100); u8w(f[3], nn.user, 128); nn.insecure = f[5][0] == '1'; nn.grp = -1; net_norm(&nn);
                    nn.grp = f[6][0] == '0' ? 0 : f[6][0] == '1' ? 1 : (net_kind(nn.url) == 0 && !net_is_unc(nn.url)) ? 0 : 1;
                    int dup = 0; for (int i = 0; i < nNets; i++) if (!_wcsicmp(nets[i].url, nn.url) && nets[i].grp == nn.grp && nets[i].video == nn.video) { dup = 1; break; }
                    if (!dup) { nets[nNets++] = nn; added++; }
                }
                s = e ? e + 1 : s + strlen(s);
            }
            free(t); if (added) { net_save(); impNets += added; }
        } else if (!_wcsicmp(fd.cFileName, L"sources.txt")) {                    /* fusion des adresses sources */
            char *t = read_all(full); if (!t) continue; char *p = t;
            while (*p) {
                char *e = strchr(p, '\n'); size_t len = e ? (size_t)(e - p) : strlen(p);
                char line[1300]; if (len > 1299) len = 1299; memcpy(line, p, len); line[len] = 0;
                while (len && line[len - 1] == '\r') line[--len] = 0;
                p = e ? e + 1 : p + strlen(p);
                char *bar = strchr(line, '|'); if (!bar) continue; *bar = 0;
                wchar_t fw[300], uw[1100]; u8w(line, fw, 300); u8w(bar + 1, uw, 1100);
                if (safe_file_name(fw) && wcsncmp(uw, L"http", 4) == 0) sources_rewrite(NULL, fw, uw);
            }
            free(t);
        } else if (!_wcsicmp(fd.cFileName, MYFILE)) {                          /* mes chaines : fusion sans doublons */
            load_channels(); int before = nChans; parse_m3u(full, 0);
            for (int j = before; j < nChans; j++)
                for (int i = 0; i < before; i++) if (chans[i].file == 0 && !strcmp(chans[i].url, chans[j].url)) { chans[j].file = -1; break; }
            if (nChans > before) { save_own(-1); impCount++; }
        } else if (is_m3u_name(fd.cFileName)) {                                /* playlists : remplacees */
            wchar_t d[MAX_PATH]; dest_path(fd.cFileName, d); if (CopyFileW(full, d, FALSE)) impCount++;
        }
    } while (FindNextFileW(h, &fd));
    FindClose(h);
}

static void act_import_zip(void) {
    wchar_t zip[MAX_PATH] = L""; OPENFILENAMEW o; memset(&o, 0, sizeof o);
    wchar_t ad[MAX_PATH]; archive_dir(ad); CreateDirectoryW(ad, NULL);
    o.lStructSize = sizeof o; o.hwndOwner = hMgr; o.lpstrFile = zip; o.nMaxFile = MAX_PATH; o.lpstrInitialDir = ad; o.lpstrTitle = L"Importer une archive IPTV (dossier archive)";
    o.lpstrFilter = L"Archive ZIP\0*.zip\0"; o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_EXPLORER;
    if (!GetOpenFileNameW(&o)) return;
    wchar_t tmp[MAX_PATH], args[2000]; GetTempPathW(MAX_PATH, tmp);
    wchar_t dir[MAX_PATH]; _snwprintf(dir, MAX_PATH - 1, L"%slav_import_%lu", tmp, GetTickCount()); dir[MAX_PATH - 1] = 0;
    CreateDirectoryW(dir, NULL);
    _snwprintf(args, 1999, L"-x -f \"%s\" -C \"%s\"", zip, dir); args[1999] = 0;
    HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); int ec = run_tar(args);
    impCount = 0; impNets = 0; if (ec == 0) import_walk(dir);
    SetCursor(old); rm_tree(dir);
    if (ec != 0) MessageBoxW(hMgr, L"Archive illisible (zip invalide, ou tar.exe de Windows absent).", L"IPTV", MB_ICONERROR);
    else { wchar_t m[420]; _snwprintf(m, 419, L"Import terminé : %d playlist(s) traitée(s), %d source(s) Dossiers/Réseaux ajoutée(s).\nLes playlists de même nom ont été remplacées ; vos chaînes ont été fusionnées ; les sources déjà présentes ne sont pas dupliquées.%s", impCount, impNets, impNets ? L"\n\nLes mots de passe sont à ressaisir (demandés à la première connexion)." : L""); m[419] = 0; MessageBoxW(hMgr, m, L"Iptv/NetWork", MB_ICONINFORMATION); netSrc = -1; netmgr_fill(0); netmgr_fill(1); }
}



/* ================= parametres : versions et mise a jour ================= */
#define LAV_VERSION L"1.36"
#define WM_SET_ONLINE (WM_APP + 10)
#define WM_SET_UPD    (WM_APP + 11)
static HWND hSet, hsVal[5], hsStatus, hsUpd, hsRestart;
static int setDone, onlineState;                       /* 0 recherche, 1 ok, 2 echec */
static wchar_t onlineTag[64], onlineName[200], onlineHash[24], updMsg[240];
static char onlineUrl[700];
static volatile int updRunning, updOk;
static COLORREF statusClr;

static int json_str(const char *j, const char *key, char *out, int n) {
    char k[64]; snprintf(k, sizeof k, "\"%s\"", key); const char *p = strstr(j, k); if (!p) return 0;
    p += strlen(k); while (*p && *p != '"') p++; if (*p != '"') return 0; p++;
    int i = 0; while (*p && *p != '"' && i < n - 1) out[i++] = *p++; out[i] = 0; return 1;
}
static void exe_dir(wchar_t *d) { GetModuleFileNameW(NULL, d, MAX_PATH); wchar_t *p = wcsrchr(d, L'\\'); if (p) *p = 0; }
static void get_prop(const char *name, wchar_t *out, int n) {
    char *v = p_get_property_string(mpv, name);
    if (v) { u8w(v, out, n); p_free(v); } else wcsncpy(out, L"inconnue", n);
}

static DWORD WINAPI fetch_thread(LPVOID a) {
    HWND h = (HWND)a; wchar_t tmp[MAX_PATH], api[] = L"https://api.github.com/repos/shinchiro/mpv-winbuild-cmake/releases/latest";
    GetTempPathW(MAX_PATH, tmp); wcscat(tmp, L"lav_release.json");
    onlineState = 2; DeleteUrlCacheEntryW(api);
    if (SUCCEEDED(URLDownloadToFileW(NULL, api, tmp, 0, NULL))) {
        char *j = read_all(tmp);
        if (j) {
            char tag[64];
            if (json_str(j, "tag_name", tag, 64)) {
                u8w(tag, onlineTag, 64);
                const char *p = j;
                while ((p = strstr(p, "\"browser_download_url\""))) {
                    char url[700];
                    if (json_str(p, "browser_download_url", url, 700)) {
                        const char *b = strstr(url, "/mpv-dev-x86_64-");
                        if (b && isdigit((unsigned char)b[16])) {
                            strcpy(onlineUrl, url); u8w(b + 1, onlineName, 200);
                            const char *g = strstr(b, "-git-"); onlineHash[0] = 0;
                            if (g) { char hs[8]; strncpy(hs, g + 5, 7); hs[7] = 0; u8w(hs, onlineHash, 24); }
                            onlineState = 1; break;
                        }
                    }
                    p += 21;
                }
            }
            free(j);
        }
        DeleteFileW(tmp);
    }
    if (IsWindow(h)) PostMessage(h, WM_SET_ONLINE, 0, 0);
    return 0;
}

static int update_available(void) {
    if (onlineState != 1) return 0;
    wchar_t d[MAX_PATH], vf[MAX_PATH]; exe_dir(d); _snwprintf(vf, MAX_PATH - 1, L"%s\\libmpv.version", d); vf[MAX_PATH - 1] = 0;
    char *t = read_all(vf);
    if (t) { wchar_t w[64]; u8w(t, w, 64); free(t); wchar_t *e = w + wcslen(w); while (e > w && (e[-1] == L'\r' || e[-1] == L'\n' || e[-1] == L' ')) *--e = 0; if (!wcscmp(w, onlineTag)) return 0; }
    wchar_t inst[256]; get_prop("mpv-version", inst, 256);
    if (onlineHash[0] && wcsstr(inst, onlineHash)) return 0;
    return 1;
}

static int find_file(const wchar_t *dir, const wchar_t *name, wchar_t *out) {
    wchar_t pat[MAX_PATH]; _snwprintf(pat, MAX_PATH - 1, L"%s\\*", dir); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd); if (h == INVALID_HANDLE_VALUE) return 0; int found = 0;
    do {
        if (!wcscmp(fd.cFileName, L".") || !wcscmp(fd.cFileName, L"..")) continue;
        wchar_t full[MAX_PATH]; _snwprintf(full, MAX_PATH - 1, L"%s\\%s", dir, fd.cFileName); full[MAX_PATH - 1] = 0;
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) { if (find_file(full, name, out)) { found = 1; break; } }
        else if (!_wcsicmp(fd.cFileName, name)) { wcscpy(out, full); found = 1; break; }
    } while (FindNextFileW(h, &fd));
    FindClose(h); return found;
}

static void upd_status(HWND h, const wchar_t *m) { wcsncpy(updMsg, m, 239); updMsg[239] = 0; if (IsWindow(h)) PostMessage(h, WM_SET_UPD, 0, 0); }

static DWORD WINAPI update_thread(LPVOID a) {
    HWND h = (HWND)a; updRunning = 1; updOk = 0;
    wchar_t dir[MAX_PATH], ex[MAX_PATH], arc[MAX_PATH], seven[MAX_PATH] = L"", url[800], newdll[MAX_PATH] = L"";
    GetTempPathW(MAX_PATH, dir); wcscat(dir, L"lav_update\\"); CreateDirectoryW(dir, NULL);
    _snwprintf(ex, MAX_PATH - 1, L"%sx", dir); ex[MAX_PATH - 1] = 0; CreateDirectoryW(ex, NULL);
    _snwprintf(arc, MAX_PATH - 1, L"%sasset.7z", dir); arc[MAX_PATH - 1] = 0;
    u8w(onlineUrl, url, 800);
    upd_status(h, L"Téléchargement de libmpv…"); DeleteUrlCacheEntryW(url);
    if (FAILED(URLDownloadToFileW(NULL, url, arc, 0, NULL))) { upd_status(h, L"Échec du téléchargement."); goto done; }
    {
        const wchar_t *cand[2] = { L"%ProgramFiles%\\7-Zip\\7z.exe", L"%ProgramFiles(x86)%\\7-Zip\\7z.exe" };
        for (int i = 0; i < 2 && !seven[0]; i++) { wchar_t e[MAX_PATH]; ExpandEnvironmentStringsW(cand[i], e, MAX_PATH); if (GetFileAttributesW(e) != INVALID_FILE_ATTRIBUTES) wcscpy(seven, e); }
        if (!seven[0]) {
            _snwprintf(seven, MAX_PATH - 1, L"%s7zr.exe", dir); seven[MAX_PATH - 1] = 0;
            upd_status(h, L"Téléchargement de l'extracteur 7-Zip…");
            if (FAILED(URLDownloadToFileW(NULL, L"https://www.7-zip.org/a/7zr.exe", seven, 0, NULL))) { upd_status(h, L"Extracteur 7-Zip introuvable (hors ligne ?)."); goto done; }
        }
    }
    upd_status(h, L"Extraction…");
    {
        wchar_t cmdl[2400]; _snwprintf(cmdl, 2399, L"\"%s\" x -y \"-o%s\" \"%s\" *.dll -r", seven, ex, arc); cmdl[2399] = 0;
        STARTUPINFOW si; memset(&si, 0, sizeof si); si.cb = sizeof si; PROCESS_INFORMATION pi;
        if (!CreateProcessW(NULL, cmdl, NULL, NULL, FALSE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) { upd_status(h, L"Extraction impossible."); goto done; }
        WaitForSingleObject(pi.hProcess, 180000); CloseHandle(pi.hThread); CloseHandle(pi.hProcess);
    }
    if (!find_file(ex, L"libmpv-2.dll", newdll) && !find_file(ex, L"mpv-2.dll", newdll)) { upd_status(h, L"DLL introuvable dans l'archive."); goto done; }
    {
        WIN32_FILE_ATTRIBUTE_DATA fa; if (!GetFileAttributesExW(newdll, GetFileExInfoStandard, &fa) || fa.nFileSizeLow < 1000000) { upd_status(h, L"Fichier téléchargé invalide."); goto done; }
        upd_status(h, L"Installation…");
        wchar_t old[MAX_PATH]; _snwprintf(old, MAX_PATH - 1, L"%s.old", gDllPath); old[MAX_PATH - 1] = 0;
        DeleteFileW(old);
        int had = GetFileAttributesW(gDllPath) != INVALID_FILE_ATTRIBUTES;
        if (had && !MoveFileExW(gDllPath, old, MOVEFILE_REPLACE_EXISTING)) { upd_status(h, L"Impossible de remplacer la DLL (droits d'\u00e9criture ?)."); goto done; }
        if (!CopyFileW(newdll, gDllPath, FALSE)) { if (had) MoveFileExW(old, gDllPath, MOVEFILE_REPLACE_EXISTING); upd_status(h, L"Copie de la DLL impossible (dossier en \u00e9criture seule ?)."); goto done; }
        wchar_t d[MAX_PATH], vf[MAX_PATH]; exe_dir(d); _snwprintf(vf, MAX_PATH - 1, L"%s\\libmpv.version", d); vf[MAX_PATH - 1] = 0;
        char t8[80]; w8(onlineTag, t8, sizeof t8);
        HANDLE f = CreateFileW(vf, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, 0, NULL);
        if (f != INVALID_HANDLE_VALUE) { DWORD w; WriteFile(f, t8, (DWORD)strlen(t8), &w, NULL); CloseHandle(f); }
        updOk = 1; upd_status(h, L"Mise à jour installée. Redémarrez le lecteur pour l'appliquer.");
    }
done:
    updRunning = 0; if (IsWindow(h)) PostMessage(h, WM_SET_UPD, 0, 0);
    return 0;
}


/* ================= bibliotheque FFmpeg (dossier codec) ================= */
#define WM_SET_FFONLINE (WM_APP + 12)
#define WM_SET_FFUPD    (WM_APP + 13)
#define FF_URL_GYAN     L"https://www.gyan.dev/ffmpeg/builds/ffmpeg-release-essentials.zip"
static wchar_t ffOnlineVer[64], ffUrl2[300], ffInstVer[160], ffMsg[240];
static int ffOnlineState;                               /* 0 recherche, 1 ok, 2 echec */
static volatile int ffUpdRunning, ffUpdOk, ffAbort;

static void codec_dir(wchar_t *d) { exe_dir(d); wcscat(d, L"\\codec"); }
static void ff_path(wchar_t *p) { codec_dir(p); wcscat(p, L"\\ffmpeg.exe"); }
static int ff_present(void) { wchar_t p[MAX_PATH]; ff_path(p); return GetFileAttributesW(p) != INVALID_FILE_ATTRIBUTES; }
static void ff_status(HWND h, const wchar_t *m) { wcsncpy(ffMsg, m, 239); ffMsg[239] = 0; if (IsWindow(h)) PostMessage(h, WM_SET_FFUPD, 0, 0); }

/* lance une commande et recupere sa sortie (stdout + stderr) */
static int run_capture(const wchar_t *cmdline, char *out, int n, DWORD timeout) {
    SECURITY_ATTRIBUTES sa = { sizeof sa, NULL, TRUE }; HANDLE r, w; out[0] = 0;
    if (!CreatePipe(&r, &w, &sa, 0)) return -1;
    SetHandleInformation(r, HANDLE_FLAG_INHERIT, 0);
    STARTUPINFOW si; memset(&si, 0, sizeof si); si.cb = sizeof si; si.dwFlags = STARTF_USESTDHANDLES; si.hStdOutput = w; si.hStdError = w;
    wchar_t cl[1200]; wcsncpy(cl, cmdline, 1199); cl[1199] = 0; PROCESS_INFORMATION pi;
    if (!CreateProcessW(NULL, cl, NULL, NULL, TRUE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) { CloseHandle(r); CloseHandle(w); return -1; }
    CloseHandle(w);
    int len = 0; DWORD got;
    while (len < n - 1 && ReadFile(r, out + len, n - 1 - len, &got, NULL) && got) len += (int)got;
    out[len] = 0; CloseHandle(r);
    if (WaitForSingleObject(pi.hProcess, timeout) != WAIT_OBJECT_0) TerminateProcess(pi.hProcess, 1);
    DWORD ec = 1; GetExitCodeProcess(pi.hProcess, &ec); CloseHandle(pi.hThread); CloseHandle(pi.hProcess); return (int)ec;
}

static void ff_installed_version(wchar_t *out, int n) {
    wchar_t p[MAX_PATH], cl[MAX_PATH + 40]; char b[1500];
    if (!ff_present()) { wcsncpy(out, L"non installé", n); out[n - 1] = 0; return; }
    ff_path(p); _snwprintf(cl, MAX_PATH + 39, L"\"%s\" -version", p); cl[MAX_PATH + 39] = 0;
    run_capture(cl, b, sizeof b, 8000);
    char *v = strstr(b, "version ");
    if (!v) { wcsncpy(out, L"version inconnue", n); out[n - 1] = 0; return; }
    v += 8; char tok[160]; int i = 0;
    while (*v && *v != ' ' && *v != '\r' && *v != '\n' && i < 159) tok[i++] = *v++;
    tok[i] = 0; u8w(tok, out, n);
}

static int http_get_text(const char *url, char *out, int n) {
    int len = 0; out[0] = 0;
    HINTERNET hi = InternetOpenA("Mozilla/5.0 LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0); if (!hi) return 0;
    DWORD to = 10000; InternetSetOptionA(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionA(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to);
    HINTERNET hu = InternetOpenUrlA(hi, url, "Accept: */*\r\n", (DWORD)-1, INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE, 0);
    if (hu) {
        DWORD code = 0, cl = sizeof code; HttpQueryInfoA(hu, HTTP_QUERY_STATUS_CODE | HTTP_QUERY_FLAG_NUMBER, &code, &cl, NULL);
        if (code == 200) { DWORD got; while (len < n - 1 && InternetReadFile(hu, out + len, n - 1 - len, &got) && got) len += (int)got; }
        InternetCloseHandle(hu);
    }
    InternetCloseHandle(hi);
    if (len > 0) out[len] = 0;
    return len > 0;
}

/* telechargement avec progression (wininet) */
static int http_download(const wchar_t *urlw, const wchar_t *dest, HWND h, const wchar_t *label) {
    char url[700]; w8(urlw, url, sizeof url); int ok = 0;
    HINTERNET hi = InternetOpenA("Mozilla/5.0 LecteurAV", INTERNET_OPEN_TYPE_PRECONFIG, NULL, NULL, 0);
    if (hi) { DWORD to = 20000; InternetSetOptionA(hi, INTERNET_OPTION_CONNECT_TIMEOUT, &to, sizeof to); InternetSetOptionA(hi, INTERNET_OPTION_RECEIVE_TIMEOUT, &to, sizeof to); }
    HINTERNET hu = hi ? InternetOpenUrlA(hi, url, NULL, 0, INTERNET_FLAG_RELOAD | INTERNET_FLAG_NO_CACHE_WRITE | INTERNET_FLAG_KEEP_CONNECTION, 0) : NULL;
    if (hu) {
        DWORD code = 0, cl = sizeof code; HttpQueryInfoA(hu, HTTP_QUERY_STATUS_CODE | HTTP_QUERY_FLAG_NUMBER, &code, &cl, NULL);
        DWORD tl = 0, tll = sizeof tl; HttpQueryInfoA(hu, HTTP_QUERY_CONTENT_LENGTH | HTTP_QUERY_FLAG_NUMBER, &tl, &tll, NULL);
        if (code == 200) {
            HANDLE f = CreateFileW(dest, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, 0, NULL);
            if (f != INVALID_HANDLE_VALUE) {
                static BYTE buf[65536]; DWORD got, last = 0; unsigned long long tot = 0; ok = 1;
                for (;;) {
                    if (ffAbort) { ok = 0; break; }
                    if (!InternetReadFile(hu, buf, sizeof buf, &got)) { ok = 0; break; }
                    if (!got) break;
                    DWORD w; if (!WriteFile(f, buf, got, &w, NULL) || w != got) { ok = 0; break; }
                    tot += got;
                    if (GetTickCount() - last > 300) {
                        last = GetTickCount(); wchar_t m[200];
                        if (tl) _snwprintf(m, 199, L"%s   %d %%   (%.0f / %.0f Mo)", label, (int)(tot * 100 / tl), tot / 1048576.0, tl / 1048576.0);
                        else _snwprintf(m, 199, L"%s   %.0f Mo", label, tot / 1048576.0);
                        m[199] = 0; ff_status(h, m);
                    }
                }
                CloseHandle(f);
                if (ok && tl && tot < tl) ok = 0;
            }
        }
        InternetCloseHandle(hu);
    }
    if (hi) InternetCloseHandle(hi);
    if (!ok) DeleteFileW(dest);
    return ok;
}

static DWORD WINAPI ff_fetch_thread(LPVOID a) {
    HWND h = (HWND)a; char b[16384], v[64] = ""; ffOnlineState = 2; ffOnlineVer[0] = 0; ffUrl2[0] = 0;
    ff_installed_version(ffInstVer, 160);
    if (http_get_text("https://www.gyan.dev/ffmpeg/builds/release-version", b, 64)) {
        int i = 0; for (const char *p = b; *p && i < 31 && (isdigit((unsigned char)*p) || *p == '.'); p++) v[i++] = *p; v[i] = 0;
    }
    if (!v[0] && http_get_text("https://api.github.com/repos/GyanD/codexffmpeg/releases/latest", b, sizeof b)) json_str(b, "tag_name", v, 32);
    if (v[0] && isdigit((unsigned char)v[0])) {
        u8w(v, ffOnlineVer, 64);
        _snwprintf(ffUrl2, 299, L"https://github.com/GyanD/codexffmpeg/releases/download/%s/ffmpeg-%s-essentials_build.zip", ffOnlineVer, ffOnlineVer); ffUrl2[299] = 0;
        ffOnlineState = 1;
    }
    if (IsWindow(h)) PostMessage(h, WM_SET_FFONLINE, 0, 0);
    if (hMain && h != hMain && IsWindow(hMain)) PostMessage(hMain, WM_SET_FFONLINE, 0, 0);        /* barre du haut */
    return 0;
}

static int ff_update_available(void) {
    if (ffOnlineState != 1) return 0;
    if (!ff_present()) return 1;
    size_t l = wcslen(ffOnlineVer);
    if (!wcsncmp(ffInstVer, ffOnlineVer, l) && (ffInstVer[l] == 0 || ffInstVer[l] == L'-')) return 0;
    return 1;
}

/* telecharge, extrait (tar.exe de Windows) et installe ffmpeg.exe dans le dossier codec */
static int ff_install(HWND h) {
    wchar_t cd[MAX_PATH], tmp[MAX_PATH], zip[MAX_PATH], ex[MAX_PATH], dst[MAX_PATH], old[MAX_PATH], newexe[MAX_PATH] = L"", args[2600]; int ok = 0;
    codec_dir(cd); CreateDirectoryW(cd, NULL);
    GetTempPathW(MAX_PATH, tmp); wcscat(tmp, L"lav_ffmpeg"); rm_tree(tmp); CreateDirectoryW(tmp, NULL);
    _snwprintf(zip, MAX_PATH - 1, L"%s\\ffmpeg.zip", tmp); zip[MAX_PATH - 1] = 0;
    _snwprintf(ex, MAX_PATH - 1, L"%s\\x", tmp); ex[MAX_PATH - 1] = 0; CreateDirectoryW(ex, NULL);
    ff_status(h, L"Téléchargement de FFmpeg…");
    if (!http_download(FF_URL_GYAN, zip, h, L"Téléchargement de FFmpeg") && !(ffUrl2[0] && http_download(ffUrl2, zip, h, L"Téléchargement de FFmpeg"))) {
        ff_status(h, L"Échec du téléchargement de FFmpeg (hors ligne ?)."); goto done;
    }
    ff_status(h, L"Extraction de FFmpeg…");
    _snwprintf(args, 2599, L"-x -f \"%s\" -C \"%s\" \"*/bin/ffmpeg.exe\"", zip, ex); args[2599] = 0; run_tar(args);
    if (!find_file(ex, L"ffmpeg.exe", newexe)) {                       /* repli : extraction complete */
        _snwprintf(args, 2599, L"-x -f \"%s\" -C \"%s\"", zip, ex); args[2599] = 0; run_tar(args);
        if (!find_file(ex, L"ffmpeg.exe", newexe)) { ff_status(h, L"ffmpeg.exe introuvable dans l'archive (tar.exe requis)."); goto done; }
    }
    {
        WIN32_FILE_ATTRIBUTE_DATA fa; char b[600]; wchar_t cl[MAX_PATH + 40];
        if (!GetFileAttributesExW(newexe, GetFileExInfoStandard, &fa) || fa.nFileSizeLow < 10000000) { ff_status(h, L"Fichier FFmpeg invalide."); goto done; }
        _snwprintf(cl, MAX_PATH + 39, L"\"%s\" -version", newexe); cl[MAX_PATH + 39] = 0;
        run_capture(cl, b, sizeof b, 15000);
        if (!strstr(b, "ffmpeg version")) { ff_status(h, L"Le FFmpeg téléchargé ne démarre pas (x64 requis)."); goto done; }
    }
    ff_status(h, L"Installation de FFmpeg…");
    ff_path(dst); _snwprintf(old, MAX_PATH - 1, L"%s.old", dst); old[MAX_PATH - 1] = 0; DeleteFileW(old);
    {
        int had = GetFileAttributesW(dst) != INVALID_FILE_ATTRIBUTES;
        if (had && !MoveFileExW(dst, old, MOVEFILE_REPLACE_EXISTING)) { ff_status(h, L"Impossible de remplacer ffmpeg.exe (capture en cours ?)."); goto done; }
        if (!CopyFileW(newexe, dst, FALSE)) { if (had) MoveFileExW(old, dst, MOVEFILE_REPLACE_EXISTING); ff_status(h, L"Copie impossible (dossier codec en écriture seule ?)."); goto done; }
        DeleteFileW(old);
    }
    ff_installed_version(ffInstVer, 160);
    ok = 1; ff_status(h, L"FFmpeg installé.");
done:
    rm_tree(tmp);
    return ok;
}

static DWORD WINAPI ff_update_thread(LPVOID a) {
    HWND h = (HWND)a; ffUpdRunning = 1; ffUpdOk = 0; ffAbort = 0;
    ffUpdOk = ff_install(h);
    ffUpdRunning = 0; if (IsWindow(h)) PostMessage(h, WM_SET_FFUPD, 0, 0);
    return 0;
}

static COLORREF ffStatusClr; static HWND hsFf[3], hsFfStatus, hsFfUpd;
static void set_ff_refresh(void) {
    int pres = ff_present();
    if (ffOnlineState == 0) { SetWindowTextW(hsFf[2], L"Recherche en ligne\u2026"); ffStatusClr = C_DIM; SetWindowTextW(hsFfStatus, L""); }
    else if (ffOnlineState == 2) { SetWindowTextW(hsFf[2], L"Indisponible (hors ligne ?)"); ffStatusClr = C_DIM;
        SetWindowTextW(hsFfStatus, pres ? L"Impossible de v\u00e9rifier la derni\u00e8re version." : L"FFmpeg n'est pas install\u00e9 et la v\u00e9rification en ligne a \u00e9chou\u00e9."); }
    else {
        SetWindowTextW(hsFf[2], ffOnlineVer);
        if (!pres) { ffStatusClr = C_ACC; SetWindowTextW(hsFfStatus, L"FFmpeg n'est pas install\u00e9 \u2014 cliquez sur l'ic\u00f4ne \u2193 pour l'installer."); }
        else if (ff_update_available()) { ffStatusClr = C_ACC; SetWindowTextW(hsFfStatus, L"Mise \u00e0 jour disponible \u2014 cliquez sur l'ic\u00f4ne \u2193 pour recharger FFmpeg."); }
        else { ffStatusClr = RGB(60, 200, 90); SetWindowTextW(hsFfStatus, L"\u25cf  FFmpeg est \u00e0 jour."); }
    }
    if (ffUpdRunning || ffMsg[0]) { SetWindowTextW(hsFfStatus, ffMsg); ffStatusClr = ffUpdOk ? RGB(60, 200, 90) : C_ACC; }
    if (capRunning) { SetWindowTextW(hsFfStatus, L"Arr\u00eatez l'enregistrement avant de mettre \u00e0 jour FFmpeg."); ffStatusClr = C_ACC; }
    SetWindowTextW(hsFf[1], ffInstVer[0] ? ffInstVer : L"\u2026");
    EnableWindow(hsFfUpd, ffOnlineState == 1 && !ffUpdRunning && !capRunning && (!pres || ff_update_available()));
    InvalidateRect(hSet, NULL, TRUE);
}

/* ================= barre du haut : etat de FFmpeg (orange) + icone parametres ================= */
static wchar_t topMsg[120]; static int topHover, spLastPage; static RECT rTopGear, rTopMsg;
static void top_refresh(void) {
    topMsg[0] = 0;
    if (!ff_present()) wcscpy(topMsg, L"●  FFmpeg non installé");
    else if (ffOnlineState == 1) wcscpy(topMsg, ff_update_available() ? L"●  FFmpeg : mise à jour disponible" : L"●  FFmpeg à jour");
    else if (ffOnlineState == 2 && ffInstVer[0]) { _snwprintf(topMsg, 119, L"●  FFmpeg %s", ffInstVer); topMsg[119] = 0; }
    if (hTop) InvalidateRect(hTop, NULL, FALSE);
}
static LRESULT CALLBACK TopProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc0 = BeginPaint(h, &ps); RECT rc; GetClientRect(h, &rc);
        HDC dc = CreateCompatibleDC(dc0); HBITMAP bm = CreateCompatibleBitmap(dc0, rc.right, rc.bottom); HGDIOBJ ob = SelectObject(dc, bm);
        fill(dc, &rc, C_BAR); frect(dc, 0, rc.bottom - 1, rc.right, rc.bottom, C_TROU);
        int bs = rc.bottom - 2; SetRect(&rTopGear, rc.right - S(8) - bs, 1, rc.right - S(8), rc.bottom - 1);
        if (topMsg[0]) { SetRect(&rTopMsg, rTopGear.left - S(10) - S(340), 0, rTopGear.left - S(8), rc.bottom - 1); text(dc, topMsg, &rTopMsg, topHover == 2 ? RGB(255, 190, 90) : RGB(255, 152, 0), fUI, DT_RIGHT | DT_END_ELLIPSIS); }
        else SetRectEmpty(&rTopMsg);
        if (topHover == 1) fill(dc, &rTopGear, C_HOT);
        { int cx = (rTopGear.left + rTopGear.right) / 2, cy = (rTopGear.top + rTopGear.bottom) / 2; POINT g[32]; double R = S(9), r = S(6.5);
          for (int i = 0; i < 8; i++) { double b = i * 3.14159265 / 4; double a[4] = { b - 0.30, b - 0.17, b + 0.17, b + 0.30 }; double rad[4] = { r, R, R, r };
              for (int k = 0; k < 4; k++) { g[i * 4 + k].x = cx + (LONG)(rad[k] * cos(a[k])); g[i * 4 + k].y = cy + (LONG)(rad[k] * sin(a[k])); } }
          poly(dc, g, 32, topHover == 1 ? RGB(255, 152, 0) : C_FG);
          SetDCBrushColor(dc, topHover == 1 ? C_HOT : C_BAR); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN));
          Ellipse(dc, cx - S(3), cy - S(3), cx + S(3) + 1, cy + S(3) + 1); }
        BitBlt(dc0, 0, 0, rc.right, rc.bottom, dc, 0, 0, SRCCOPY); SelectObject(dc, ob); DeleteObject(bm); DeleteDC(dc); EndPaint(h, &ps); return 0; }
    case WM_MOUSEMOVE: {
        POINT p = { GET_X_LPARAM(lp), GET_Y_LPARAM(lp) }; int t = PtInRect(&rTopGear, p) ? 1 : PtInRect(&rTopMsg, p) ? 2 : 0;
        if (t != topHover) { topHover = t; InvalidateRect(h, NULL, FALSE); }
        TRACKMOUSEEVENT tme = { sizeof tme, TME_LEAVE, h, 0 }; TrackMouseEvent(&tme); return 0; }
    case WM_MOUSELEAVE: topHover = 0; InvalidateRect(h, NULL, FALSE); return 0;
    case WM_SETCURSOR: if (topHover) { SetCursor(LoadCursor(NULL, IDC_HAND)); return TRUE; } break;
    case WM_LBUTTONDOWN: { POINT p = { GET_X_LPARAM(lp), GET_Y_LPARAM(lp) };
        if (PtInRect(&rTopGear, p)) settings_open(spLastPage); else if (PtInRect(&rTopMsg, p)) settings_open(3);
        return 0; }
    }
    return DefWindowProc(h, m, wp, lp);
}

static void set_refresh(void) {
    wchar_t v[300];
    if (onlineState == 0) { SetWindowTextW(hsVal[4], L"Recherche en ligne…"); statusClr = C_DIM; SetWindowTextW(hsStatus, L""); }
    else if (onlineState == 2) { SetWindowTextW(hsVal[4], L"Indisponible (hors ligne ?)"); statusClr = C_DIM; SetWindowTextW(hsStatus, L"Impossible de vérifier la dernière version."); }
    else {
        _snwprintf(v, 299, L"%s   ·   %s", onlineTag, onlineName); v[299] = 0; SetWindowTextW(hsVal[4], v);
        if (update_available()) { statusClr = C_ACC; SetWindowTextW(hsStatus, L"Mise à jour disponible — cliquez sur l'icône ↓ pour l'installer."); }
        else { statusClr = RGB(60, 200, 90); SetWindowTextW(hsStatus, L"●  libmpv est à jour."); }
    }
    if (updRunning || updMsg[0]) { SetWindowTextW(hsStatus, updMsg); statusClr = updOk ? RGB(60, 200, 90) : C_ACC; }
    EnableWindow(hsUpd, onlineState == 1 && !updRunning && !updOk && update_available());
    ShowWindow(hsRestart, updOk ? SW_SHOW : SW_HIDE);
    InvalidateRect(hSet, NULL, TRUE);
}


/* ---------- mise a jour de l'application depuis un fichier zip (listes et configuration conservees) ---------- */
static int find_file_rec(const wchar_t *dir, const wchar_t *name, wchar_t *out, int depth) {
    wchar_t pat[MAX_PATH]; _snwprintf(pat, MAX_PATH - 1, L"%s\\*", dir); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd); if (h == INVALID_HANDLE_VALUE) return 0; int found = 0;
    do {
        if (!wcscmp(fd.cFileName, L".") || !wcscmp(fd.cFileName, L"..")) continue;
        wchar_t f[MAX_PATH]; _snwprintf(f, MAX_PATH - 1, L"%s\\%s", dir, fd.cFileName); f[MAX_PATH - 1] = 0;
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) { if (depth < 4 && _wcsicmp(fd.cFileName, L"source") && find_file_rec(f, name, out, depth + 1)) { found = 1; break; } }
        else if (!_wcsicmp(fd.cFileName, name)) { wcscpy(out, f); found = 1; break; }
    } while (FindNextFileW(h, &fd));
    FindClose(h); return found;
}
static void copy_missing(const wchar_t *src, const wchar_t *dst) {       /* copie uniquement ce qui n'existe pas encore */
    wchar_t pat[MAX_PATH]; _snwprintf(pat, MAX_PATH - 1, L"%s\\*", src); pat[MAX_PATH - 1] = 0;
    WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW(pat, &fd); if (h == INVALID_HANDLE_VALUE) return;
    CreateDirectoryW(dst, NULL);
    do {
        if (!wcscmp(fd.cFileName, L".") || !wcscmp(fd.cFileName, L"..")) continue;
        wchar_t a[MAX_PATH], b[MAX_PATH]; _snwprintf(a, MAX_PATH - 1, L"%s\\%s", src, fd.cFileName); _snwprintf(b, MAX_PATH - 1, L"%s\\%s", dst, fd.cFileName); a[MAX_PATH - 1] = b[MAX_PATH - 1] = 0;
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) copy_missing(a, b);
        else if (GetFileAttributesW(b) == INVALID_FILE_ATTRIBUTES) CopyFileW(a, b, TRUE);
    } while (FindNextFileW(h, &fd));
    FindClose(h);
}
static int act_update_app(HWND owner) {
    wchar_t zip[MAX_PATH] = L""; OPENFILENAMEW o; memset(&o, 0, sizeof o);
    o.lStructSize = sizeof o; o.hwndOwner = owner; o.lpstrFile = zip; o.nMaxFile = MAX_PATH; o.lpstrTitle = L"Choisir le zip de la nouvelle version";
    o.lpstrFilter = L"Archive ZIP\0*.zip\0"; o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_EXPLORER;
    if (!GetOpenFileNameW(&o)) return 0;
    wchar_t tmp[MAX_PATH], dir[MAX_PATH], args[2000], newExe[MAX_PATH] = L"";
    GetTempPathW(MAX_PATH, tmp); _snwprintf(dir, MAX_PATH - 1, L"%slav_upd_%lu", tmp, GetTickCount()); dir[MAX_PATH - 1] = 0;
    CreateDirectoryW(dir, NULL);
    _snwprintf(args, 1999, L"-x -f \"%s\" -C \"%s\"", zip, dir); args[1999] = 0;
    HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); int ec = run_tar(args); SetCursor(old);
    if (ec != 0) { rm_tree(dir); MessageBoxW(owner, L"Archive illisible (zip invalide, ou tar.exe de Windows absent).", L"Mise à jour", MB_ICONERROR); return 0; }
    if (!find_file_rec(dir, L"lecteur.exe", newExe, 0)) { rm_tree(dir); MessageBoxW(owner, L"Ce zip ne contient pas de fichier lecteur.exe.", L"Mise à jour", MB_ICONERROR); return 0; }
    WIN32_FILE_ATTRIBUTE_DATA fa; unsigned char mz[2] = { 0, 0 }; DWORD rd = 0; HANDLE hf = CreateFileW(newExe, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL);
    if (hf != INVALID_HANDLE_VALUE) { ReadFile(hf, mz, 2, &rd, NULL); CloseHandle(hf); }
    if (!GetFileAttributesExW(newExe, GetFileExInfoStandard, &fa) || fa.nFileSizeLow < 100000 || mz[0] != 'M' || mz[1] != 'Z') {
        rm_tree(dir); MessageBoxW(owner, L"Le fichier lecteur.exe du zip n'est pas valide.", L"Mise à jour", MB_ICONERROR); return 0; }
    if (MessageBoxW(owner, L"Installer la nouvelle version du lecteur ?\n\nVos listes IPTV, vos chaînes et la configuration sont conservées.\nL'application redémarrera.", L"Mise à jour", MB_YESNO | MB_ICONQUESTION) != IDYES) { rm_tree(dir); return 0; }
    wchar_t cur[MAX_PATH], bak[MAX_PATH], base[MAX_PATH]; GetModuleFileNameW(NULL, cur, MAX_PATH);
    _snwprintf(bak, MAX_PATH - 1, L"%s.old", cur); bak[MAX_PATH - 1] = 0; DeleteFileW(bak);
    if (!MoveFileExW(cur, bak, MOVEFILE_REPLACE_EXISTING)) { rm_tree(dir); MessageBoxW(owner, L"Impossible de remplacer l'application (dossier protégé en écriture ?).", L"Mise à jour", MB_ICONERROR); return 0; }
    if (!CopyFileW(newExe, cur, FALSE)) {
        MoveFileExW(bak, cur, MOVEFILE_REPLACE_EXISTING); rm_tree(dir);
        MessageBoxW(owner, L"Installation impossible : l'ancienne version a été restaurée.", L"Mise à jour", MB_ICONERROR); return 0; }
    /* nouveaux fichiers eventuels du zip (ex. listes iptv) : ajoutes seulement s'ils n'existent pas */
    { wchar_t *p = wcsrchr(newExe, L'\\'); if (p) { *p = 0; wchar_t src[MAX_PATH], dst[MAX_PATH]; _snwprintf(src, MAX_PATH - 1, L"%s\\iptv", newExe); src[MAX_PATH - 1] = 0;
        exe_dir(base); _snwprintf(dst, MAX_PATH - 1, L"%s\\iptv", base); dst[MAX_PATH - 1] = 0; copy_missing(src, dst); } }
    /* sources.txt : fusion des adresses (pour pouvoir actualiser les nouvelles playlists) */
    { wchar_t *p = wcsrchr(newExe, L'\\'); (void)p; wchar_t sp[MAX_PATH]; _snwprintf(sp, MAX_PATH - 1, L"%s\\iptv\\sources.txt", newExe); sp[MAX_PATH - 1] = 0;
      char *t = read_all(sp);
      if (t) { char *q = t; while (*q) {
          char *e = strchr(q, '\n'); size_t len = e ? (size_t)(e - q) : strlen(q);
          char line[1300]; if (len > 1299) len = 1299; memcpy(line, q, len); line[len] = 0;
          while (len && line[len - 1] == '\r') line[--len] = 0;
          q = e ? e + 1 : q + strlen(q);
          char *bar = strchr(line, '|'); if (!bar) continue; *bar = 0;
          wchar_t fw[300], uw[1100]; u8w(line, fw, 300); u8w(bar + 1, uw, 1100);
          wchar_t dp[MAX_PATH]; exe_dir(base); _snwprintf(dp, MAX_PATH - 1, L"%s\\iptv\\%s", base, fw); dp[MAX_PATH - 1] = 0;
          if (safe_file_name(fw) && !wcsncmp(uw, L"http", 4) && GetFileAttributesW(dp) != INVALID_FILE_ATTRIBUTES) sources_rewrite(NULL, fw, uw);
      } free(t); } }
    rm_tree(dir);
    ShellExecuteW(NULL, L"open", cur, NULL, NULL, SW_SHOWNORMAL);
    return 1;
}


/* ---------- mise a jour de l'application depuis GitHub (agentia-GIT/P-Lite) ---------- */
#define APP_VER_URL "https://raw.githubusercontent.com/agentia-GIT/P-Lite/main/version.txt"
#define APP_EXE_URL L"https://raw.githubusercontent.com/agentia-GIT/P-Lite/main/lecteur.exe"
static wchar_t gNewVer[32];
static int ver_cmp(const wchar_t *a, const wchar_t *b) {
    for (;;) {
        while (*a && !iswdigit(*a)) a++; while (*b && !iswdigit(*b)) b++;
        if (!*a && !*b) return 0;
        long x = 0, y = 0; while (iswdigit(*a)) x = x * 10 + (*a++ - L'0'); while (iswdigit(*b)) y = y * 10 + (*b++ - L'0');
        if (x != y) return x < y ? -1 : 1;
    }
}
static int app_remote_version(wchar_t *out) {                          /* version publiee dans le depot */
    char b[96], url[200]; out[0] = 0; snprintf(url, sizeof url, "%s?t=%lu", APP_VER_URL, (unsigned long)GetTickCount());   /* evite le cache de GitHub (5 min) */
    if (!http_get_text(url, b, sizeof b)) return 0;
    int n = 0; for (char *p = b; *p && n < 30; p++) { if ((*p >= '0' && *p <= '9') || *p == '.') out[n++] = (wchar_t)*p; else if (n) break; }
    out[n] = 0; return n > 0;
}
static int app_swap(HWND owner, const wchar_t *newExe) {              /* remplace lecteur.exe (l'ancien devient .old) */
    wchar_t cur[MAX_PATH], bak[MAX_PATH]; GetModuleFileNameW(NULL, cur, MAX_PATH);
    _snwprintf(bak, MAX_PATH - 1, L"%s.old", cur); bak[MAX_PATH - 1] = 0; DeleteFileW(bak);
    if (!MoveFileExW(cur, bak, MOVEFILE_REPLACE_EXISTING)) { MessageBoxW(owner, L"Impossible de remplacer l'application (dossier protégé en écriture ?).", L"Mise à jour", MB_ICONERROR); return 0; }
    if (!CopyFileW(newExe, cur, FALSE)) { MoveFileExW(bak, cur, MOVEFILE_REPLACE_EXISTING); MessageBoxW(owner, L"Installation impossible : l'ancienne version a été restaurée.", L"Mise à jour", MB_ICONERROR); return 0; }
    ShellExecuteW(NULL, L"open", cur, NULL, NULL, SW_SHOWNORMAL); return 1;
}
static int app_install_online(HWND owner) {                           /* telecharge lecteur.exe depuis GitHub puis l'installe */
    wchar_t tmp[MAX_PATH], f[MAX_PATH]; GetTempPathW(MAX_PATH, tmp); _snwprintf(f, MAX_PATH - 1, L"%slav_new_%lu.exe", tmp, GetTickCount()); f[MAX_PATH - 1] = 0;
    HCURSOR old = SetCursor(LoadCursor(NULL, IDC_WAIT)); ffAbort = 0; wchar_t eu[260]; _snwprintf(eu, 259, L"%s?t=%lu", APP_EXE_URL, (unsigned long)GetTickCount()); eu[259] = 0; int ok = http_download(eu, f, NULL, L"Lecteur A/V"); SetCursor(old);
    WIN32_FILE_ATTRIBUTE_DATA fa; unsigned char mz[2] = { 0, 0 }; DWORD rd = 0;
    if (ok) { HANDLE hf = CreateFileW(f, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL); if (hf != INVALID_HANDLE_VALUE) { ReadFile(hf, mz, 2, &rd, NULL); CloseHandle(hf); } }
    if (!ok || !GetFileAttributesExW(f, GetFileExInfoStandard, &fa) || fa.nFileSizeLow < 100000 || mz[0] != 'M' || mz[1] != 'Z') {
        DeleteFileW(f); MessageBoxW(owner, L"Téléchargement de la nouvelle version impossible.", L"Mise à jour", MB_ICONERROR); return 0; }
    int r = app_swap(owner, f); DeleteFileW(f); return r;
}
static void app_ini(wchar_t *p) { exe_dir(p); wcscat(p, L"\\capture.ini"); }
static void default_lists_once(void) {                                  /* listes ajoutees par defaut, une seule fois (le dossier iptv n'est jamais ecrase) */
    wchar_t ip[MAX_PATH], d[MAX_PATH], f[MAX_PATH], b[16]; app_ini(ip); exe_dir(d); wcscat(d, L"\\iptv"); CreateDirectoryW(d, NULL);
    GetPrivateProfileStringW(L"capture", L"liste_iptvorg", L"", b, 16, ip);
    if (b[0] != L'1') {
        _snwprintf(f, MAX_PATH - 1, L"%s\\IPTV_org.m3u", d); f[MAX_PATH - 1] = 0;
        if (GetFileAttributesW(f) != INVALID_FILE_ATTRIBUTES || download_playlist(L"https://iptv-org.github.io/iptv/index.m3u", f)) {
            wcscpy(iptvDir, d); sources_rewrite(NULL, L"IPTV_org.m3u", L"https://iptv-org.github.io/iptv/index.m3u");
            WritePrivateProfileStringW(L"capture", L"liste_iptvorg", L"1", ip);
        }
    }
    GetPrivateProfileStringW(L"capture", L"radio_best8090", L"", b, 16, ip);
    if (b[0] != L'1') {
        static const char E[] = "\r\n#EXTINF:-1 group-title=\"Musique\",Best Of 80s & 90s\r\nhttps://live.streamthe.world/xmihjmb00g4tv\r\n";
        _snwprintf(f, MAX_PATH - 1, L"%s\\Musique_80_90.m3u", d); f[MAX_PATH - 1] = 0;
        char *t = read_all(f); int has = t && strstr(t, "xmihjmb00g4tv"); int had = t != NULL; free(t);
        if (!has) {
            HANDLE h = CreateFileW(f, FILE_APPEND_DATA, 0, NULL, OPEN_ALWAYS, 0, NULL);
            if (h != INVALID_HANDLE_VALUE) { DWORD w; if (!had) WriteFile(h, "#EXTM3U\r\n", 9, &w, NULL); WriteFile(h, E, (DWORD)strlen(E), &w, NULL); CloseHandle(h); }
        }
        WritePrivateProfileStringW(L"capture", L"radio_best8090", L"1", ip);
    }
}
static DWORD WINAPI app_check_thread(LPVOID p) {                       /* verification au demarrage */
    (void)p; wchar_t v[32], ref[32] = L"", ip[MAX_PATH];
    for (int i = 0; i < 3; i++) {                                       /* version d'abord (avant les telechargements de listes), 3 essais */
        if (app_remote_version(v)) {
            if (ver_cmp(LAV_VERSION, v) < 0) {
                app_ini(ip); GetPrivateProfileStringW(L"capture", L"maj_refus", L"", ref, 32, ip);
                if (wcscmp(ref, v)) { wcscpy(gNewVer, v); PostMessage(hMain, WM_LAV_NEWVER, 0, 0); }
            }
            break;
        }
        Sleep(3000);
    }
    default_lists_once();
    return 0;
}

static LRESULT CALLBACK SetProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_CTLCOLORSTATIC: {
        int id = GetDlgCtrlID((HWND)lp);
        SetTextColor((HDC)wp, (id >= 410 && id < 420) || (id >= 450 && id < 460) ? C_FG : id == 420 ? statusClr : id == 421 ? ffStatusClr : C_DIM); SetBkMode((HDC)wp, TRANSPARENT); return (LRESULT)brDlg; }
    case WM_DRAWITEM: {
        DRAWITEMSTRUCT *d = (DRAWITEMSTRUCT *)lp;
        if (d->CtlID == 430 || d->CtlID == 432) {                      /* icone de mise a jour : fleche vers le bas sur une base */
            int dis = (d->itemState & ODS_DISABLED) != 0; RECT r = d->rcItem;
            fill(d->hDC, &r, dis ? C_BAR : ((d->itemState & ODS_SELECTED) ? C_TROU : C_HOT));
            COLORREF c = dis ? C_DIM : C_ACC; int cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2;
            frect(d->hDC, cx - S(2), cy - S(8), cx + S(2), cy + S(1), c);
            POINT t[3] = { { cx - S(7), cy }, { cx + S(7), cy }, { cx, cy + S(7) } }; poly(d->hDC, t, 3, c);
            frect(d->hDC, cx - S(8), cy + S(9), cx + S(8), cy + S(11), c);
        } else draw_btn(d, d->CtlID == 431);
        return TRUE; }
    case WM_SET_ONLINE: case WM_SET_UPD: set_refresh(); return 0;
    case WM_SET_FFONLINE: set_ff_refresh(); return 0;
    case WM_SET_FFUPD: if (ffUpdRunning) SetWindowTextW(hsFfStatus, ffMsg); else set_ff_refresh(); return 0;
    case WM_COMMAND:
        switch (LOWORD(wp)) {
        case 430: if (!updRunning) { updMsg[0] = 0; CloseHandle(CreateThread(NULL, 0, update_thread, h, 0, NULL)); Sleep(20); set_refresh(); } break;
        case 431: { wchar_t e[MAX_PATH]; GetModuleFileNameW(NULL, e, MAX_PATH); ShellExecuteW(NULL, L"open", e, NULL, NULL, SW_SHOWNORMAL); setDone = 1; PostMessage(hMain, WM_CLOSE, 0, 0); } break;
        case 434: { wchar_t v[32], t[160]; HCURSOR oc = SetCursor(LoadCursor(NULL, IDC_WAIT)); int ok = app_remote_version(v); SetCursor(oc);
            if (!ok) { SetWindowTextW(hsVal[0], LAV_VERSION); MessageBoxW(h, L"Impossible de joindre GitHub pour vérifier la version.", L"Mise à jour", MB_ICONINFORMATION); break; }
            if (ver_cmp(LAV_VERSION, v) < 0) {
                _snwprintf(t, 159, L"%s   —   version %s disponible", LAV_VERSION, v); t[159] = 0; SetWindowTextW(hsVal[0], t);
                _snwprintf(t, 159, L"La version %s est disponible (vous avez la %s).\n\nL'installer maintenant ?\nVos listes et votre configuration sont conservées.", v, LAV_VERSION); t[159] = 0;
                if (MessageBoxW(h, t, L"Mise à jour", MB_YESNO | MB_ICONQUESTION) == IDYES && app_install_online(h)) { setDone = 1; PostMessage(hMain, WM_CLOSE, 0, 0); }
            } else { _snwprintf(t, 159, L"%s   —   à jour", LAV_VERSION); t[159] = 0; SetWindowTextW(hsVal[0], t); }
        } break;
        case 433: if (!updRunning && !ffUpdRunning && !capRunning) { if (act_update_app(h)) { setDone = 1; PostMessage(hMain, WM_CLOSE, 0, 0); } } break;
        case 432: if (!ffUpdRunning && !capRunning) { ffMsg[0] = 0; CloseHandle(CreateThread(NULL, 0, ff_update_thread, h, 0, NULL)); Sleep(20); set_ff_refresh(); } break;
        case IDCANCEL: if (!updRunning && !ffUpdRunning) setDone = 1; break;
        }
        return 0;
    case WM_CLOSE: if (!updRunning && !ffUpdRunning) setDone = 1; return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

/* ================= fenetre PARAMETRES : IPTV, Dossiers, Reseaux, Systeme (design clair, menu lateral) ================= */
static HWND tabCtl[4][40]; static int tabN[4], curTab;
static struct { int y; const wchar_t *t; } spCap[3][4]; static int spCapN[3];
static HFONT fSpT, fSpS, fSpH, fSpN, fSpB; static HBRUSH brSpCard;
static COLORREF side_col(int y, int h) { double k = h ? (double)y / h : 0; return RGB((int)(14 + 18 * k), (int)(22 + 38 * k), (int)(40 + 62 * k)); }
static COLORREF mix2(COLORREF a, COLORREF b, double f) { return RGB((int)(GetRValue(a) + (GetRValue(b) - GetRValue(a)) * f), (int)(GetGValue(a) + (GetGValue(b) - GetGValue(a)) * f), (int)(GetBValue(a) + (GetBValue(b) - GetBValue(a)) * f)); }
static void sp_fonts(void) {
    if (fSpT) return;
    fSpT = CreateFontW(-MulDiv(21, dpi, 72), 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    fSpS = CreateFontW(-MulDiv(10, dpi, 72), 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    fSpH = CreateFontW(-MulDiv(11, dpi, 72), 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    fSpN = CreateFontW(-MulDiv(11, dpi, 72), 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    fSpB = CreateFontW(-MulDiv(10, dpi, 72), 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    brSpCard = CreateSolidBrush(N_CARD);
}
static void sp_round(HDC dc, const RECT *r, COLORREF fc, COLORREF line, int rad) {
    HPEN pn = CreatePen(PS_SOLID, 1, line); HBRUSH br = CreateSolidBrush(fc); HGDIOBJ op = SelectObject(dc, pn), ob = SelectObject(dc, br);
    RoundRect(dc, r->left, r->top, r->right, r->bottom, rad * 2, rad * 2); SelectObject(dc, op); SelectObject(dc, ob); DeleteObject(pn); DeleteObject(br);
}
static void sp_gear(HDC dc, int cx, int cy, double R, COLORREF col, COLORREF hole) {
    POINT g[32]; double r = R * 0.72;
    for (int i = 0; i < 8; i++) { double b = i * 3.14159265 / 4; double a[4] = { b - 0.30, b - 0.17, b + 0.17, b + 0.30 }; double rad[4] = { r, R, R, r };
        for (int k = 0; k < 4; k++) { g[i * 4 + k].x = cx + (LONG)(rad[k] * cos(a[k])); g[i * 4 + k].y = cy + (LONG)(rad[k] * sin(a[k])); } }
    poly(dc, g, 32, col); SetDCBrushColor(dc, hole); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN));
    int h = (int)(R * 0.33); Ellipse(dc, cx - h, cy - h, cx + h + 1, cy + h + 1);
}
static void sp_icon(HDC dc, int kind, int cx, int cy, COLORREF c, COLORREF bg) {     /* petits pictogrammes dessines au trait */
    HPEN pn = CreatePen(PS_SOLID, S(2), c), op = (HPEN)SelectObject(dc, pn); HBRUSH ob = (HBRUSH)SelectObject(dc, GetStockObject(NULL_BRUSH));
    if (kind == 0) {                                                       /* IPTV : television */
        RoundRect(dc, cx - S(11), cy - S(6), cx + S(11), cy + S(9), S(5), S(5));
        MoveToEx(dc, cx - S(5), cy - S(11), NULL); LineTo(dc, cx, cy - S(6)); LineTo(dc, cx + S(5), cy - S(11));
    } else if (kind == 1) {                                                /* Dossiers : classeur */
        POINT f[7] = { { cx - S(11), cy - S(8) }, { cx - S(3), cy - S(8) }, { cx, cy - S(5) }, { cx + S(11), cy - S(5) }, { cx + S(11), cy + S(9) }, { cx - S(11), cy + S(9) }, { cx - S(11), cy - S(8) } };
        Polyline(dc, f, 7);
    } else if (kind == 2) {                                                /* Reseaux : globe */
        Ellipse(dc, cx - S(10), cy - S(10), cx + S(11), cy + S(11)); Ellipse(dc, cx - S(4), cy - S(10), cx + S(5), cy + S(11));
        MoveToEx(dc, cx - S(10), cy, NULL); LineTo(dc, cx + S(11), cy);
    }
    SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(pn);
    if (kind == 3) sp_gear(dc, cx, cy, S(11), c, bg);                      /* Systeme : engrenage */
}
static int sp_btn_style(UINT id) {                                         /* 0 neutre, 1 principal, 2 orange, 3 danger */
    if (id == M_ADDC || id == M_ADDP || id == 700 || id == 710 || id == 431) return 1;
    if (id == 701 || id == 711) return 2;
    if (id == M_DEL || id == 703 || id == 713) return 3;
    return 0;
}
static void sp_draw_btn(const DRAWITEMSTRUCT *d) {
    HDC dc = d->hDC; RECT r = d->rcItem; int dis = (d->itemState & ODS_DISABLED) != 0, sel = (d->itemState & ODS_SELECTED) != 0; wchar_t t[96]; GetWindowTextW(d->hwndItem, t, 96);
    if (d->CtlID == IDCANCEL) {                                            /* bouton Fermer de la barre laterale */
        RECT cr; GetClientRect(GetParent(d->hwndItem), &cr); RECT wr; GetWindowRect(d->hwndItem, &wr); POINT p = { wr.left, wr.top }; ScreenToClient(GetParent(d->hwndItem), &p);
        fill(dc, &r, side_col(p.y + (r.bottom - r.top) / 2, cr.bottom));
        sp_round(dc, &r, sel ? RGB(60, 84, 130) : RGB(38, 58, 96), RGB(70, 96, 146), S(8)); text(dc, t, &r, RGB(225, 233, 248), fSpB, DT_CENTER); return; }
    if (d->CtlID == 430 || d->CtlID == 432) {                              /* icone de mise a jour : fleche vers le bas */
        fill(dc, &r, N_CARD); sp_round(dc, &r, dis ? RGB(226, 232, 240) : (sel ? RGB(0, 120, 108) : N_TEAL), dis ? N_LINE : N_TEAL, S(7));
        COLORREF c = dis ? RGB(160, 174, 192) : RGB(255, 255, 255); int cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2;
        frect(dc, cx - S(2), cy - S(8), cx + S(2), cy + S(1), c); POINT tp[3] = { { cx - S(7), cy }, { cx + S(7), cy }, { cx, cy + S(7) } }; poly(dc, tp, 3, c);
        frect(dc, cx - S(8), cy + S(9), cx + S(8), cy + S(11), c); return; }
    int st = sp_btn_style(d->CtlID); COLORREF fc, lc, tc;
    if (dis) { fc = RGB(226, 232, 240); lc = RGB(226, 232, 240); tc = RGB(148, 163, 184); }
    else if (st == 1) { fc = sel ? RGB(0, 120, 108) : N_TEAL; lc = fc; tc = RGB(255, 255, 255); }
    else if (st == 2) { fc = sel ? RGB(214, 112, 14) : N_ORANGE; lc = fc; tc = RGB(255, 255, 255); }
    else if (st == 3) { fc = sel ? RGB(254, 226, 226) : N_CARD; lc = N_RED; tc = N_RED; }
    else { fc = sel ? RGB(226, 232, 240) : N_CARD; lc = RGB(203, 213, 225); tc = N_TXT; }
    fill(dc, &r, N_BG); sp_round(dc, &r, fc, lc, S(8)); text(dc, t, &r, tc, fSpB, DT_CENTER);
}
static void sp_draw_nav(const DRAWITEMSTRUCT *d) {
    HDC dc = d->hDC; RECT r = d->rcItem; int id = (int)d->CtlID - 600, act = id == curTab;
    RECT cr; GetClientRect(GetParent(d->hwndItem), &cr); RECT wr; GetWindowRect(d->hwndItem, &wr); POINT p = { wr.left, wr.top }; ScreenToClient(GetParent(d->hwndItem), &p);
    COLORREF bg = side_col(p.y + (r.bottom - r.top) / 2, cr.bottom); fill(dc, &r, bg);
    RECT pill = r; pill.left += S(2); pill.right -= S(2);
    if (act) { sp_round(dc, &pill, mix2(bg, RGB(255, 255, 255), 0.13), mix2(bg, RGB(255, 255, 255), 0.13), S(10)); frect(dc, r.left + S(2), r.top + S(10), r.left + S(6), r.bottom - S(10), N_ORANGE); }
    COLORREF c = act ? RGB(255, 255, 255) : RGB(168, 184, 212);
    sp_icon(dc, id, r.left + S(34), (r.top + r.bottom) / 2, act ? N_ORANGE : c, mix2(bg, RGB(255, 255, 255), act ? 0.13 : 0));
    wchar_t t[64]; GetWindowTextW(d->hwndItem, t, 64); RECT tr = r; tr.left += S(62); text(dc, t, &tr, c, fSpN, DT_LEFT);
}
static void draw_page(HDC dc, int w, int h) {
    static const wchar_t *ttl[4] = { L"IPTV et musique", L"Dossiers", L"Réseaux", L"Système" };
    static const wchar_t *sub[4] = { L"Vos playlists de chaînes TV et de radios : ajoutez, actualisez, importez ou exportez vos listes.",
        L"Les dossiers de cet ordinateur qui contiennent vos musiques ou vos vidéos (type audio ou vidéo au choix).",
        L"Partages réseau (Windows, FTP, WebDAV) et liens MEGA. Les mots de passe sont enregistrés de façon chiffrée.",
        L"Versions installées et mises à jour : application, bibliothèque de lecture (libmpv) et FFmpeg pour la capture." };
    int SB = SP_SBW, BAN = SP_BAN;
    for (int y = 0; y < h; y += S(3)) { RECT b = { 0, y, SB, y + S(3) }; fill(dc, &b, side_col(y, h)); }       /* barre laterale degradee */
    RECT cont = { SB, 0, w, h }; fill(dc, &cont, N_BG);
    for (int x = SB; x < w; x += S(4)) { RECT b = { x, 0, x + S(4), BAN }; fill(dc, &b, mix2(RGB(0, 137, 123), RGB(30, 96, 200), (double)(x - SB) / (w - SB))); }   /* bandeau */
    frect(dc, SB, BAN, w, BAN + S(3), mix2(RGB(0, 137, 123), RGB(30, 96, 200), 0.5));
    /* marque */
    { RECT lg = { S(20), S(22), S(62), S(64) }; HPEN pn = CreatePen(PS_SOLID, 1, N_ORANGE); HBRUSH br = CreateSolidBrush(N_ORANGE); HGDIOBJ op = SelectObject(dc, pn), ob = SelectObject(dc, br);
      Ellipse(dc, lg.left, lg.top, lg.right, lg.bottom); SelectObject(dc, op); SelectObject(dc, ob); DeleteObject(pn); DeleteObject(br);
      text(dc, L"P", &lg, RGB(255, 255, 255), fSpT, DT_CENTER);
      RECT t1 = { S(72), S(18), SB - S(8), S(46) }, t2 = { S(72), S(44), SB - S(8), S(66) };
      text(dc, L"P-Lite", &t1, RGB(255, 255, 255), fSpT, DT_LEFT); text(dc, L"Paramètres", &t2, RGB(150, 170, 205), fSpS, DT_LEFT); }
    { wchar_t v[64]; _snwprintf(v, 63, L"Version %s", LAV_VERSION); v[63] = 0; RECT vr = { S(20), h - S(112), SB - S(10), h - S(92) }; text(dc, v, &vr, RGB(120, 140, 178), fSpS, DT_LEFT); }
    /* titre de page */
    { RECT a = { SB + S(24), S(12), w - S(20), S(50) }; text(dc, ttl[curTab], &a, RGB(255, 255, 255), fSpT, DT_LEFT);
      RECT b = { SB + S(24), S(50), w - S(24), BAN - S(4) }; SetBkMode(dc, TRANSPARENT); SetTextColor(dc, RGB(226, 240, 250)); SelectObject(dc, fSpS);
      DrawTextW(dc, sub[curTab], -1, &b, DT_WORDBREAK | DT_NOPREFIX); }
    if (curTab < 3) {                                                      /* intitules des groupes de boutons */
        for (int g = 0; g < spCapN[curTab]; g++) {
            RECT c = { SP_BX, spCap[curTab][g].y, SP_BX + SP_BW, spCap[curTab][g].y + S(18) };
            text(dc, spCap[curTab][g].t, &c, N_SUB, fSmall, DT_LEFT); frect(dc, SP_BX, spCap[curTab][g].y + S(19), SP_BX + SP_BW, spCap[curTab][g].y + S(20), N_LINE); }
    } else {                                                               /* cartes de la page Systeme */
        int CL = SB + SP_MARG, CW = w - CL - SP_MARG, y1 = BAN + S(18), y2 = y1 + S(84) + S(14), y3 = y2 + S(206) + S(14);
        RECT c1 = { CL, y1, CL + CW, y1 + S(84) }, c2 = { CL, y2, CL + CW, y2 + S(206) }, c3 = { CL, y3, CL + CW, y3 + S(176) };
        const RECT *cs[3] = { &c1, &c2, &c3 }; const wchar_t *ct[3] = { L"Application", L"Lecture audio et vidéo  (libmpv)", L"Capture d'écran  (FFmpeg)" };
        for (int i = 0; i < 3; i++) { sp_round(dc, cs[i], N_CARD, N_LINE, S(10)); frect(dc, cs[i]->left + S(2), cs[i]->top + S(14), cs[i]->left + S(6), cs[i]->top + S(32), N_TEAL);
            RECT tr = { cs[i]->left + S(18), cs[i]->top + S(10), cs[i]->right - S(10), cs[i]->top + S(36) }; text(dc, ct[i], &tr, N_TXT, fSpH, DT_LEFT); }
    }
}
static void mgr_show_tab(int t) {
    curTab = t;
    for (int k = 0; k < 4; k++) for (int i = 0; i < tabN[k]; i++) ShowWindow(tabCtl[k][i], k == t ? SW_SHOW : SW_HIDE);
    if (hsRestart) ShowWindow(hsRestart, (t == 3 && updOk) ? SW_SHOW : SW_HIDE);
    for (int k = 0; k < 4; k++) { HWND b = GetDlgItem(hMgr, 600 + k); if (b) InvalidateRect(b, NULL, FALSE); }
    InvalidateRect(hMgr, NULL, FALSE);
    if (t == 0) SetFocus(hLv); else if (t < 3 && hNetLv[t - 1]) SetFocus(hNetLv[t - 1]);
}
static COLORREF sp_status_clr(COLORREF c) { return c == C_ACC ? RGB(217, 119, 6) : c == RGB(60, 200, 90) ? N_GREEN : N_SUB; }
static void sp_lv_custom(NMLVCUSTOMDRAW *cd, HWND lv, LRESULT *res) {
    switch (cd->nmcd.dwDrawStage) {
    case CDDS_PREPAINT: *res = CDRF_NOTIFYITEMDRAW; return;
    case CDDS_ITEMPREPAINT: *res = CDRF_NOTIFYSUBITEMDRAW; return;
    case CDDS_ITEMPREPAINT | CDDS_SUBITEM: {
        int r = (int)cd->nmcd.dwItemSpec, sel = (ListView_GetItemState(lv, r, LVIS_SELECTED) & LVIS_SELECTED) != 0;
        COLORREF bg = sel ? RGB(204, 235, 231) : (r & 1) ? RGB(246, 249, 252) : RGB(255, 255, 255);
        if (lv == hLv && cd->iSubItem == 4) {                              /* indicateur d'etat : pastille coloree */
            RECT rc; ListView_GetSubItemRect(lv, r, 4, LVIR_BOUNDS, &rc); HDC dc = cd->nmcd.hdc; fill(dc, &rc, bg);
            int s2 = (r >= 0 && r < 1024) ? rowState[r] : 0; COLORREF col = s2 == 1 ? N_GREEN : s2 == 2 ? N_RED : RGB(148, 163, 184);
            int cx = (rc.left + rc.right) / 2, cy = (rc.top + rc.bottom) / 2, rad = S(6);
            SetDCBrushColor(dc, col); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN)); Ellipse(dc, cx - rad, cy - rad, cx + rad + 1, cy + rad + 1);
            *res = CDRF_SKIPDEFAULT; return; }
        cd->clrTextBk = bg; cd->clrText = N_TXT; *res = CDRF_NEWFONT; return; }
    }
    *res = CDRF_DODEFAULT;
}
static LRESULT CALLBACK MgrProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc0 = BeginPaint(h, &ps); RECT rc; GetClientRect(h, &rc);
        HDC dc = CreateCompatibleDC(dc0); HBITMAP bm = CreateCompatibleBitmap(dc0, rc.right, rc.bottom); HGDIOBJ ob = SelectObject(dc, bm);
        draw_page(dc, rc.right, rc.bottom); BitBlt(dc0, 0, 0, rc.right, rc.bottom, dc, 0, 0, SRCCOPY); SelectObject(dc, ob); DeleteObject(bm); DeleteDC(dc); EndPaint(h, &ps); return 0; }
    case WM_CTLCOLORSTATIC: {
        int id = GetDlgCtrlID((HWND)lp);
        COLORREF c = (id >= 410 && id < 420) || (id >= 450 && id < 460) ? N_TXT : id == 420 ? sp_status_clr(statusClr) : id == 421 ? sp_status_clr(ffStatusClr) : N_SUB;
        SetTextColor((HDC)wp, c); SetBkColor((HDC)wp, N_CARD); SetBkMode((HDC)wp, OPAQUE); return (LRESULT)brSpCard; }
    case WM_DRAWITEM: { DRAWITEMSTRUCT *di = (DRAWITEMSTRUCT *)lp; if (di->CtlID >= 600 && di->CtlID <= 603) sp_draw_nav(di); else sp_draw_btn(di); return TRUE; }
    case WM_NOTIFY: {
        NMHDR *nh = (NMHDR *)lp;
        if (nh->code == NM_DBLCLK && (nh->hwndFrom == hNetLv[0] || nh->hwndFrom == hNetLv[1])) { netmgr_do(nh->hwndFrom == hNetLv[1], 2); return 0; }
        if (nh->code == HDN_BEGINTRACKW || nh->code == HDN_DIVIDERDBLCLICKW) { NMHEADER *nmh = (NMHEADER *)lp; if (nh->hwndFrom == ListView_GetHeader(hLv) && nmh->iItem == 4) return TRUE; return FALSE; }
        if (nh->code == NM_CUSTOMDRAW && (nh->hwndFrom == hLv || nh->hwndFrom == hNetLv[0] || nh->hwndFrom == hNetLv[1])) { LRESULT res = CDRF_DODEFAULT; sp_lv_custom((NMLVCUSTOMDRAW *)lp, nh->hwndFrom, &res); return res; }
        if (nh->hwndFrom == hLv) {
            if (nh->code == LVN_ITEMCHANGED) mgr_buttons();
            else if (nh->code == NM_DBLCLK) {
                int pl, idx; if (mgr_get(&pl, &idx)) { if (!pl) { play_channel(idx); mgrDone = 1; } else act_edit(), mgr_fill(), mgr_buttons(); }
            }
        }
        return 0; }
    case WM_COMMAND:
        switch (LOWORD(wp)) {
        case M_ADDC: act_add_channel(); mgr_fill(); mgr_buttons(); break;
        case M_ADDP: act_add_playlist(); mgr_fill(); mgr_buttons(); break;
        case M_IMP: act_import(); mgr_fill(); mgr_buttons(); break;
        case M_EDIT: act_edit(); mgr_fill(); mgr_buttons(); break;
        case M_REPL: act_replace(); mgr_fill(); mgr_buttons(); break;
        case M_REF: act_refresh(); mgr_fill(); mgr_buttons(); break;
        case M_DEL: act_delete(); mgr_fill(); mgr_buttons(); break;
        case M_EXP: act_export(); break;
        case M_IMPZ: act_import_zip(); mgr_fill(); mgr_buttons(); break;
        case M_DIR: ShellExecuteW(NULL, L"open", iptvDir, NULL, NULL, SW_SHOWNORMAL); break;
        case 600: case 601: case 602: case 603: mgr_show_tab(LOWORD(wp) - 600); break;
        case 700: case 701: case 702: case 703: case 704: netmgr_do(0, LOWORD(wp) - 700); break;
        case 710: case 711: case 712: case 713: case 714: netmgr_do(1, LOWORD(wp) - 710); break;
        case 430: case 431: case 432: case 433: case 434: SetProc(h, m, wp, lp); if (setDone) mgrDone = 1; break;
        case IDCANCEL: if (!updRunning && !ffUpdRunning) mgrDone = 1; break;
        }
        return 0;
    case WM_SET_ONLINE: case WM_SET_UPD: case WM_SET_FFONLINE: case WM_SET_FFUPD: {
        LRESULT r = SetProc(h, m, wp, lp); if ((m == WM_SET_FFONLINE || m == WM_SET_FFUPD) && !ffUpdRunning) top_refresh(); return r; }
    case WM_MGR_STATE: if (wp < 1024) { rowState[wp] = (int)lp; ListView_RedrawItems(hLv, (int)wp, (int)wp); } return 0;
    case WM_CLOSE: if (!updRunning && !ffUpdRunning) mgrDone = 1; return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

/* place un groupe de boutons : intitule + boutons empiles (cnt[g] boutons par groupe) */
static void sp_group_layout(int tab, HWND *btn, const int *cnt, const wchar_t **names, int ng) {
    int y = SP_LT, k = 0; spCapN[tab] = ng;
    for (int g = 0; g < ng; g++) {
        spCap[tab][g].y = y; spCap[tab][g].t = names[g]; y += S(24);
        for (int i = 0; i < cnt[g]; i++) { MoveWindow(btn[k++], SP_BX, y, SP_BW, S(34), TRUE); y += S(40); }
        y += S(10);
    }
}
static void sp_lv_style(HWND lv) {
    SendMessage(lv, WM_SETFONT, (WPARAM)fUI, 1);
    ListView_SetExtendedListViewStyle(lv, LVS_EX_FULLROWSELECT | LVS_EX_DOUBLEBUFFER);
    ListView_SetBkColor(lv, N_CARD); ListView_SetTextBkColor(lv, N_CARD); ListView_SetTextColor(lv, N_TXT);
    HIMAGELIST il = ImageList_Create(1, S(30), ILC_COLOR, 1, 1); ListView_SetImageList(lv, il, LVSIL_SMALL);       /* lignes plus hautes */
    HMODULE ux = LoadLibraryW(L"uxtheme.dll");
    if (ux) { HRESULT (WINAPI *st)(HWND, LPCWSTR, LPCWSTR) = (void *)GetProcAddress(ux, "SetWindowTheme"); if (st) st(lv, L"Explorer", NULL); }
}
static void sys_create(HWND par) {                                         /* page Systeme (anciennes "Parametres") */
    int CL = SP_SBW + SP_MARG, CW = SP_W - CL - SP_MARG, y1 = SP_BAN + S(18), y2 = y1 + S(84) + S(14), y3 = y2 + S(206) + S(14);
    int lw = S(200), vx = S(230), n = 0; HWND *T = tabCtl[3];
    const wchar_t *lab[5] = { L"Lecteur A/V", L"libmpv installée", L"FFmpeg intégré", L"Fichier DLL", L"Dernière version en ligne" };
    wchar_t val[5][300];
    wcscpy(val[0], LAV_VERSION); get_prop("mpv-version", val[1], 300); get_prop("ffmpeg-version", val[2], 300);
    { WIN32_FILE_ATTRIBUTE_DATA fa; wchar_t nm[MAX_PATH]; wcscpy(nm, wcsrchr(gDllPath, L'\\') ? wcsrchr(gDllPath, L'\\') + 1 : gDllPath);
      if (GetFileAttributesExW(gDllPath, GetFileExInfoStandard, &fa)) {
          FILETIME lf; SYSTEMTIME st; FileTimeToLocalFileTime(&fa.ftLastWriteTime, &lf); FileTimeToSystemTime(&lf, &st);
          _snwprintf(val[3], 299, L"%s   ·   %02d/%02d/%04d   ·   %.1f Mo", nm, st.wDay, st.wMonth, st.wYear, fa.nFileSizeLow / 1048576.0);
      } else wcscpy(val[3], nm); val[3][299] = 0; }
    wcscpy(val[4], L"Recherche en ligne…");
    for (int i = 0; i < 5; i++) {
        int y = i == 0 ? y1 + S(42) : y2 + S(44) + (i - 1) * S(32); HWND c;
        c = CreateWindowExW(0, L"STATIC", lab[i], WS_CHILD | SS_NOPREFIX, CL + S(20), y, lw, S(22), par, (HMENU)(INT_PTR)(400 + i), hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1); T[n++] = c;
        hsVal[i] = CreateWindowExW(0, L"STATIC", val[i], WS_CHILD | SS_NOPREFIX | SS_ENDELLIPSIS, CL + vx, y, i == 0 ? CW - vx - S(230) : CW - vx - S(76), S(22), par, (HMENU)(INT_PTR)(410 + i), hInst, NULL);
        SendMessage(hsVal[i], WM_SETFONT, (WPARAM)fUI, 1); T[n++] = hsVal[i];
    }
    hsUpd = CreateWindowExW(0, L"BUTTON", L"", WS_CHILD | WS_TABSTOP | BS_OWNERDRAW | WS_DISABLED, CL + CW - S(20) - S(34), y2 + S(44) + 3 * S(32) - S(4), S(34), S(30), par, (HMENU)430, hInst, NULL); T[n++] = hsUpd;
    hsStatus = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | SS_NOPREFIX, CL + S(20), y2 + S(44) + 4 * S(32) + S(4), CW - S(40), S(24), par, (HMENU)420, hInst, NULL); SendMessage(hsStatus, WM_SETFONT, (WPARAM)fUI, 1); T[n++] = hsStatus;
    T[n++] = CreateWindowExW(0, L"BUTTON", L"Vérifier les mises à jour", WS_CHILD | WS_TABSTOP | BS_OWNERDRAW, CL + CW - S(20) - S(200), y1 + S(38), S(200), S(32), par, (HMENU)434, hInst, NULL);
    hsRestart = CreateWindowExW(0, L"BUTTON", L"Redémarrer", WS_CHILD | WS_TABSTOP | BS_OWNERDRAW, CL + CW - S(170), y3 + S(176) + S(12), S(170), S(36), par, (HMENU)431, hInst, NULL);
    T[n++] = CreateWindowExW(0, L"BUTTON", L"Mettre à jour depuis un zip…", WS_CHILD | WS_TABSTOP | BS_OWNERDRAW, CL, y3 + S(176) + S(12), S(300), S(36), par, (HMENU)433, hInst, NULL);
    {   /* bibliotheque de capture : FFmpeg */
        const wchar_t *fl[3] = { L"Dossier codec", L"FFmpeg installé (capture)", L"Dernière version en ligne" };
        wchar_t cd[MAX_PATH]; codec_dir(cd);
        for (int i = 0; i < 3; i++) {
            int y = y3 + S(44) + i * S(32); HWND c = CreateWindowExW(0, L"STATIC", fl[i], WS_CHILD | SS_NOPREFIX, CL + S(20), y, lw, S(22), par, (HMENU)(INT_PTR)(440 + i), hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1); T[n++] = c;
            hsFf[i] = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | SS_NOPREFIX | SS_ENDELLIPSIS, CL + vx, y, CW - vx - S(76), S(22), par, (HMENU)(INT_PTR)(450 + i), hInst, NULL); SendMessage(hsFf[i], WM_SETFONT, (WPARAM)fUI, 1); T[n++] = hsFf[i];
        }
        SetWindowTextW(hsFf[0], cd); SetWindowTextW(hsFf[1], L"Recherche…"); SetWindowTextW(hsFf[2], L"Recherche en ligne…");
        hsFfUpd = CreateWindowExW(0, L"BUTTON", L"", WS_CHILD | WS_TABSTOP | BS_OWNERDRAW | WS_DISABLED, CL + CW - S(20) - S(34), y3 + S(44) + 2 * S(32) - S(4), S(34), S(30), par, (HMENU)432, hInst, NULL); T[n++] = hsFfUpd;
        hsFfStatus = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | SS_NOPREFIX, CL + S(20), y3 + S(44) + 3 * S(32) + S(4), CW - S(40), S(24), par, (HMENU)421, hInst, NULL); SendMessage(hsFfStatus, WM_SETFONT, (WPARAM)fUI, 1); T[n++] = hsFfStatus;
        ffStatusClr = C_DIM; ffMsg[0] = 0; ffUpdOk = 0;
    }
    tabN[3] = n; statusClr = C_DIM;
}

static void settings_open(int page) {
    static int reg = 0; iptv_init_dir(); net_load();
    if (hMgr) return;
    sp_fonts();
    if (!reg) {
        WNDCLASSW wc; memset(&wc, 0, sizeof wc);
        wc.lpfnWndProc = MgrProc; wc.hInstance = hInst; wc.lpszClassName = L"LavMgr";
        wc.hCursor = LoadCursor(NULL, IDC_ARROW); wc.hIcon = LoadIconW(hInst, MAKEINTRESOURCEW(1));
        RegisterClassW(&wc); reg = 1;
    }
    mgrDone = 0; setDone = 0; onlineState = 0; updMsg[0] = 0; updOk = 0;
    hMgr = CreateWindowExW(WS_EX_DLGMODALFRAME, L"LavMgr", L"Paramètres", WS_POPUP | WS_CAPTION | WS_SYSMENU | WS_CLIPCHILDREN, 0, 0, 300, 200, hMain, NULL, hInst, NULL);
    hSet = hMgr;
    int cw = SP_W, ch = SP_H;
    RECT wr, cr; GetWindowRect(hMgr, &wr); GetClientRect(hMgr, &cr);
    int ow = (wr.right - wr.left) - cr.right + cw, oh = (wr.bottom - wr.top) - cr.bottom + ch;
    RECT mr; GetWindowRect(hMain, &mr);
    SetWindowPos(hMgr, NULL, mr.left + ((mr.right - mr.left) - ow) / 2, mr.top + ((mr.bottom - mr.top) - oh) / 2, ow, oh, SWP_NOZORDER);
    BOOL dark = TRUE; HMODULE dwm = LoadLibraryW(L"dwmapi.dll");
    if (dwm) { HRESULT (WINAPI *f)(HWND, DWORD, LPCVOID, DWORD) = (void *)GetProcAddress(dwm, "DwmSetWindowAttribute");
               if (f) { f(hMgr, 20, &dark, sizeof dark); f(hMgr, 19, &dark, sizeof dark); } }

    /* page IPTV : liste + boutons groupes */
    hLv = CreateWindowExW(0, WC_LISTVIEWW, NULL, WS_CHILD | WS_BORDER | WS_TABSTOP | LVS_REPORT | LVS_SINGLESEL | LVS_SHOWSELALWAYS, SP_LX, SP_LT, SP_LW, SP_LH, hMgr, (HMENU)200, hInst, NULL);
    sp_lv_style(hLv);
    const wchar_t *cols[5] = { L"Nom", L"Type", L"Chaînes", L"Adresse / source", L"État" };
    int cwid[5] = { S(150), S(64), S(70), 0, S(50) };
    { RECT lr; GetClientRect(hLv, &lr); cwid[3] = lr.right - GetSystemMetrics(SM_CXVSCROLL) - cwid[0] - cwid[1] - cwid[2] - cwid[4]; if (cwid[3] < S(100)) cwid[3] = S(100); }
    for (int i = 0; i < 5; i++) {
        LVCOLUMN c; memset(&c, 0, sizeof c); c.mask = LVCF_TEXT | LVCF_WIDTH | (i == 4 ? LVCF_FMT : 0); c.pszText = (LPWSTR)cols[i]; c.cx = cwid[i];
        if (i == 4) c.fmt = LVCFMT_CENTER;
        ListView_InsertColumn(hLv, i, &c);
    }
    const wchar_t *lab[10] = { L"Ajouter une chaîne…", L"Ajouter une playlist…", L"Importer un fichier…", L"Modifier…",
                               L"Remplacer…", L"Actualiser", L"Supprimer", L"Exporter tout (zip)…", L"Importer (zip)…", L"Ouvrir le dossier" };
    for (int i = 0; i < 10; i++) mgrBtn[i] = CreateWindowExW(0, L"BUTTON", lab[i], WS_CHILD | WS_TABSTOP | BS_OWNERDRAW, SP_BX, 0, SP_BW, S(34), hMgr, (HMENU)(INT_PTR)(301 + i), hInst, NULL);
    { static const int cnt[3] = { 3, 4, 3 }; static const wchar_t *nm[3] = { L"AJOUTER", L"MODIFIER", L"SAUVEGARDE" }; sp_group_layout(0, mgrBtn, cnt, nm, 3); }

    for (int t = 0; t < 4; t++) tabN[t] = 0;
    tabCtl[0][tabN[0]++] = hLv; for (int i = 0; i < 10; i++) tabCtl[0][tabN[0]++] = mgrBtn[i];
    { HWND nc[2][16]; int nn[2] = { 0, 0 }; netmgr_create(hMgr, ch, SP_LT, nc, nn);
      for (int g = 0; g < 2; g++) {
          for (int i = 0; i < nn[g]; i++) tabCtl[1 + g][tabN[1 + g]++] = nc[g][i];
          static const int cnt[3] = { 2, 2, 1 }; static const wchar_t *nm[3] = { L"AJOUTER", L"MODIFIER", L"VÉRIFIER" }; sp_group_layout(1 + g, nc[g] + 1, cnt, nm, 3); } }
    sys_create(hMgr);
    { const wchar_t *tl[4] = { L"IPTV et musique", L"Dossiers", L"Réseaux", L"Système" };
      for (int t = 0; t < 4; t++) CreateWindowExW(0, L"BUTTON", tl[t], WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(10), S(110) + t * S(54), SP_SBW - S(20), S(46), hMgr, (HMENU)(INT_PTR)(600 + t), hInst, NULL);
      CreateWindowExW(0, L"BUTTON", L"Fermer", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, S(14), ch - S(66), SP_SBW - S(28), S(38), hMgr, (HMENU)IDCANCEL, hInst, NULL); }
    mgr_fill(); mgr_buttons();
    if (page < 0 || page > 3) page = 0;
    mgr_show_tab(page);
    CloseHandle(CreateThread(NULL, 0, ff_fetch_thread, hMgr, 0, NULL));
    CloseHandle(CreateThread(NULL, 0, fetch_thread, hMgr, 0, NULL));
    int prevMenu = menuOpen; menuOpen = 1; EnableWindow(hMain, FALSE);
    ShowWindow(hMgr, SW_SHOW); SetForegroundWindow(hMgr);
    MSG msg;
    while (!mgrDone && !setDone) {
        int r = GetMessage(&msg, NULL, 0, 0);
        if (r <= 0) { if (r == 0) PostQuitMessage((int)msg.wParam); break; }
        if (!IsDialogMessage(hMgr, &msg)) { TranslateMessage(&msg); DispatchMessage(&msg); }
    }
    spLastPage = curTab;
    { int own = 0; for (int i = 0; i < nChans; i++) if (chans[i].file == 0) own++;
      if (own) save_own(-1); }
    archive_auto();                               /* export zip horodate dans archive\ (toutes les categories) */
    EnableWindow(hMain, TRUE); DestroyWindow(hMgr); hMgr = NULL; hSet = NULL; menuOpen = prevMenu;
    SetForegroundWindow(hMain);
    top_refresh();
    /* la selection langue / categorie doit rester valide apres les modifications */
    load_channels();
    { int ok = !selList[0] || NETMODE(); for (int f = 0; f < nFiles; f++) if (!_wcsicmp(fileNames[f], selList)) ok = 1; if (!ok) { selList[0] = 0; selLang[0] = 0; selCat[0] = 0; } }
    build_cats();
    { int ok = !selLang[0]; for (int k = 0; k < nLangs; k++) if (!wcscmp(langs[k], selLang)) ok = 1; if (!ok) { selLang[0] = 0; selCat[0] = 0; } }
    build_cats();
    { int ok = !selCat[0]; for (int k = 0; k < nCats; k++) if (!wcscmp(cats[k], selCat)) ok = 1; if (!ok) selCat[0] = 0; }
    save_sel(); inval();
}



/* ================= installation des bibliotheques manquantes (dossier codec) ================= */
#define WM_INST_DONE (WM_APP + 21)
static int instState, instNeedMpv, instNeedFf; static wchar_t instErr[300];
static void make_fonts(void);
static LRESULT CALLBACK InstProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_CTLCOLORSTATIC: SetTextColor((HDC)wp, GetDlgCtrlID((HWND)lp) == 420 ? C_FG : C_DIM); SetBkMode((HDC)wp, TRANSPARENT); return (LRESULT)brDlg;
    case WM_DRAWITEM: draw_btn((DRAWITEMSTRUCT *)lp, 0); return TRUE;
    case WM_SET_UPD: if (updRunning) SetWindowTextW(GetDlgItem(h, 420), updMsg); return 0;
    case WM_SET_FFUPD: SetWindowTextW(GetDlgItem(h, 420), ffMsg); return 0;
    case WM_INST_DONE: if (instState == 0) instState = wp ? 1 : 2; return 0;
    case WM_COMMAND: if (LOWORD(wp) == IDCANCEL) { instState = 3; ffAbort = 1; } return 0;
    case WM_CLOSE: instState = 3; ffAbort = 1; return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}
static DWORD WINAPI install_thread(LPVOID a) {
    HWND h = (HWND)a; int ok = 1; instErr[0] = 0;
    if (instNeedMpv) {
        fetch_thread(h);
        if (onlineState == 1) { updMsg[0] = 0; update_thread(h); ok = updOk; if (!ok) wcsncpy(instErr, updMsg, 299); }
        else { ok = 0; wcscpy(instErr, L"Serveur de téléchargement injoignable (hors ligne ?)."); }
    }
    if (ok && instNeedFf) {
        ff_fetch_thread(h); ffUpdRunning = 1; ffAbort = 0; ffUpdOk = ff_install(h); ffUpdRunning = 0; ok = ffUpdOk;
        if (!ok) wcsncpy(instErr, ffMsg, 299);
    }
    instErr[299] = 0;
    if (IsWindow(h)) PostMessage(h, WM_INST_DONE, ok, 0);
    return 0;
}

/* renvoie 1 = installe, 0 = echec / annule, -1 = refuse a la question */
static int install_window(int needMpv, int needFf, int ask) {
    if (ask) {
        wchar_t q[600] = L"Bibliothèques manquantes dans le dossier « codec » :\n\n";
        if (needMpv) wcscat(q, L"   •  libmpv (lecture audio / vidéo)  —  environ 30 Mo\n");
        if (needFf) wcscat(q, L"   •  FFmpeg (capture d'écran)  —  environ 90 Mo\n");
        wcscat(q, L"\nLes télécharger et les installer maintenant ?");
        if (MessageBoxW(hMain, q, L"Lecteur A/V", MB_YESNO | MB_ICONQUESTION) != IDYES) return -1;
    }
    if (!fUI) make_fonts();
    if (!brDlg) { brDlg = CreateSolidBrush(C_BAR); brEdit = CreateSolidBrush(C_BG); }
    { wchar_t d[MAX_PATH]; codec_dir(d); CreateDirectoryW(d, NULL); if (needMpv) { _snwprintf(gDllPath, MAX_PATH - 1, L"%s\\libmpv-2.dll", d); gDllPath[MAX_PATH - 1] = 0; } }
    static int reg = 0;
    if (!reg) {
        WNDCLASSW wc; memset(&wc, 0, sizeof wc);
        wc.lpfnWndProc = InstProc; wc.hInstance = hInst; wc.lpszClassName = L"LavInst";
        wc.hbrBackground = brDlg; wc.hCursor = LoadCursor(NULL, IDC_ARROW); wc.hIcon = LoadIconW(hInst, MAKEINTRESOURCEW(1));
        RegisterClassW(&wc); reg = 1;
    }
    HWND h = CreateWindowExW(WS_EX_DLGMODALFRAME, L"LavInst", L"Installation des bibliothèques", WS_POPUP | WS_CAPTION | WS_SYSMENU, 0, 0, 300, 200, hMain, NULL, hInst, NULL);
    int cw = S(520), ch = S(150);
    RECT wr, cr; GetWindowRect(h, &wr); GetClientRect(h, &cr);
    int ow = (wr.right - wr.left) - cr.right + cw, oh = (wr.bottom - wr.top) - cr.bottom + ch;
    SetWindowPos(h, NULL, (GetSystemMetrics(SM_CXSCREEN) - ow) / 2, (GetSystemMetrics(SM_CYSCREEN) - oh) / 2, ow, oh, SWP_NOZORDER);
    BOOL dark = TRUE; HMODULE dwm = LoadLibraryW(L"dwmapi.dll");
    if (dwm) { HRESULT (WINAPI *f)(HWND, DWORD, LPCVOID, DWORD) = (void *)GetProcAddress(dwm, "DwmSetWindowAttribute");
               if (f) { f(h, 20, &dark, sizeof dark); f(h, 19, &dark, sizeof dark); } }
    HWND c = CreateWindowExW(0, L"STATIC", L"Installation des bibliothèques…", WS_CHILD | WS_VISIBLE, S(20), S(20), S(480), S(20), h, NULL, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1);
    c = CreateWindowExW(0, L"STATIC", L"Recherche de la dernière version…", WS_CHILD | WS_VISIBLE | SS_NOPREFIX, S(20), S(52), S(480), S(44), h, (HMENU)420, hInst, NULL); SendMessage(c, WM_SETFONT, (WPARAM)fUI, 1);
    CreateWindowExW(0, L"BUTTON", L"Annuler", WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW, cw - S(12) - S(110), ch - S(12) - S(32), S(110), S(32), h, (HMENU)IDCANCEL, hInst, NULL);
    instState = 0; instNeedMpv = needMpv; instNeedFf = needFf; onlineState = 0; updMsg[0] = 0; updOk = 0; ffAbort = 0;
    int prevMenu = menuOpen; menuOpen = 1; if (IsWindow(hMain) && IsWindowVisible(hMain)) EnableWindow(hMain, FALSE);
    ShowWindow(h, SW_SHOW); SetForegroundWindow(h);
    CloseHandle(CreateThread(NULL, 0, install_thread, h, 0, NULL));
    MSG msg;
    while (instState == 0) {
        int r = GetMessage(&msg, NULL, 0, 0);
        if (r <= 0) { instState = 3; break; }
        if (!IsDialogMessage(h, &msg)) { TranslateMessage(&msg); DispatchMessage(&msg); }
    }
    if (IsWindow(hMain)) EnableWindow(hMain, TRUE);
    DestroyWindow(h); menuOpen = prevMenu;
    if (instState == 1) {
        if (needMpv) { wchar_t e[MAX_PATH]; GetModuleFileNameW(NULL, e, MAX_PATH); ShellExecuteW(NULL, L"open", e, NULL, NULL, SW_SHOWNORMAL); }
        return 1;
    }
    if (instState == 2) {
        wchar_t t[700]; const wchar_t *hint = needMpv
            ? L"Installation manuelle : placez libmpv-2.dll (x64) dans le dossier codec, à côté de lecteur.exe.\nhttps://github.com/shinchiro/mpv-winbuild-cmake/releases"
            : L"Installation manuelle : placez ffmpeg.exe (x64) dans le dossier codec, à côté de lecteur.exe.\nhttps://www.gyan.dev/ffmpeg/builds/";
        _snwprintf(t, 699, L"%s\n\n%s", instErr, hint); t[699] = 0;
        MessageBoxW(IsWindow(hMain) ? hMain : NULL, t, L"Lecteur A/V", MB_ICONERROR);
    }
    return 0;
}


/* ================= capture video + audio du PC (FFmpeg + WASAPI loopback) ================= */
#define WM_CAP_DONE (WM_APP + 20)
#ifndef WDA_EXCLUDEFROMCAPTURE
#define WDA_EXCLUDEFROMCAPTURE 0x11
#endif
enum { CM_SCREEN, CM_ZONE, CM_WINDOW, CM_CAMERA };
static wchar_t camDev[160]; static int camSize, capQuit;       /* camera locale (DirectShow) ; camPrev : apercu en cours dans le lecteur (1 = direct, 2 = pendant l'enregistrement) */
static const wchar_t *CAM_SZ[4] = { L"", L"640x480", L"1280x720", L"1920x1080" };
typedef struct { int mode, crf, fps, abr, speed, audio, cursor, fmt, syncMs, hasZone; RECT zone; wchar_t outdir[MAX_PATH]; } CapCfg;
static CapCfg cc = { CM_SCREEN, 26, 30, 160, 1, 1, 1, 0, 0, 0, { 0, 0, 0, 0 }, L"" };
static HWND hCap, capWin, hZone;
static int capMon = -1, capHover = -1, capDrag = -1, capStopping, capCloseAfter, zoneState, zoneDrag;
static DWORD capT0;
static wchar_t capLast[MAX_PATH], capCurOut[MAX_PATH], capStatus[420], capPipeName[80];
static int capPaused, capPausing, nSeg; static DWORD capAccum; static wchar_t capFinal[MAX_PATH], segF[64][MAX_PATH];   /* pause/reprise : enregistrement par parties, assemblees a l'arret */
static void cap_apply_size(void), frame_hide(void), frame_show(const RECT *z);
static COLORREF capStatusClr;
static HANDLE capProc, capIn, capErrR, capErrThr, capStopThr, aThread, aPipe, aEvInit, aEvGo, evStop;
static char capErr[2048]; static CRITICAL_SECTION csErr; static int csInit;
static struct { RECT r; wchar_t name[96]; int primary; } mons[16]; static int nMons;
static struct { HWND h; wchar_t t[80]; } wl[48]; static int nWl;
static RECT zoneSel; static POINT zoneA;
static struct { int rate, ch, bpf; wchar_t fmt[8]; } aInfo; static volatile int aInitOk;

/* ----- configuration (capture.ini a cote de l'exe) ----- */
static void cap_ini_path(wchar_t *p) { exe_dir(p); wcscat(p, L"\\capture.ini"); }
static int ini_i(const wchar_t *k, int d) {
    wchar_t p[MAX_PATH], b[32]; cap_ini_path(p);
    GetPrivateProfileStringW(L"capture", k, L"", b, 32, p); return b[0] ? _wtoi(b) : d;
}
static void ini_si(const wchar_t *k, int v) { wchar_t p[MAX_PATH], b[32]; cap_ini_path(p); _snwprintf(b, 31, L"%d", v); WritePrivateProfileStringW(L"capture", k, b, p); }
static int clampi(int v, int lo, int hi) { return v < lo ? lo : v > hi ? hi : v; }
static int dir_exists(const wchar_t *d) { DWORD a = GetFileAttributesW(d); return a != INVALID_FILE_ATTRIBUTES && (a & FILE_ATTRIBUTE_DIRECTORY); }
static void desktop_dir(wchar_t *o) { if (FAILED(SHGetFolderPathW(NULL, CSIDL_DESKTOPDIRECTORY, NULL, SHGFP_TYPE_CURRENT, o))) o[0] = 0; }

static void cap_load(void) {
    wchar_t p[MAX_PATH]; cap_ini_path(p);
    cc.mode = clampi(ini_i(L"mode", 0), 0, 3);
    camSize = clampi(ini_i(L"cam_taille", 0), 0, 3);
    GetPrivateProfileStringW(L"capture", L"cam_peripherique", L"", camDev, 160, p);
    cc.crf = clampi(ini_i(L"crf", 26), 18, 34);
    cc.fps = clampi((ini_i(L"fps", 30) + 2) / 5 * 5, 10, 60);
    cc.abr = clampi(ini_i(L"audio_kbps", 160) / 16 * 16, 64, 320);
    cc.speed = clampi(ini_i(L"vitesse", 1), 0, 3);
    cc.audio = ini_i(L"son_pc", 1) != 0; cc.cursor = ini_i(L"curseur", 1) != 0; cc.fmt = ini_i(L"format", 0) ? 1 : 0;
    cc.syncMs = clampi(ini_i(L"decalage_audio_ms", 0), -1000, 1000);
    cc.hasZone = ini_i(L"zone_ok", 0);
    cc.zone.left = ini_i(L"zone_g", 0); cc.zone.top = ini_i(L"zone_h", 0); cc.zone.right = ini_i(L"zone_d", 0); cc.zone.bottom = ini_i(L"zone_b", 0);
    if (cc.zone.right - cc.zone.left < 16 || cc.zone.bottom - cc.zone.top < 16) cc.hasZone = 0;
    GetPrivateProfileStringW(L"capture", L"dossier", L"", cc.outdir, MAX_PATH, p);
    if (!cc.outdir[0] || !dir_exists(cc.outdir)) desktop_dir(cc.outdir);      /* defaut : bureau de l'utilisateur */
}
static void cap_save(void) {
    wchar_t p[MAX_PATH]; cap_ini_path(p);
    ini_si(L"mode", cc.mode); ini_si(L"crf", cc.crf); ini_si(L"fps", cc.fps); ini_si(L"audio_kbps", cc.abr); ini_si(L"vitesse", cc.speed);
    ini_si(L"son_pc", cc.audio); ini_si(L"curseur", cc.cursor); ini_si(L"format", cc.fmt); ini_si(L"decalage_audio_ms", cc.syncMs);
    ini_si(L"zone_ok", cc.hasZone); ini_si(L"zone_g", cc.zone.left); ini_si(L"zone_h", cc.zone.top); ini_si(L"zone_d", cc.zone.right); ini_si(L"zone_b", cc.zone.bottom);
    ini_si(L"cam_taille", camSize);
    WritePrivateProfileStringW(L"capture", L"cam_peripherique", camDev, p);
    WritePrivateProfileStringW(L"capture", L"cam_type", NULL, p); WritePrivateProfileStringW(L"capture", L"cam_url", NULL, p); WritePrivateProfileStringW(L"capture", L"cam_nom", NULL, p);   /* anciennes cles (camera IP supprimee) */
    WritePrivateProfileStringW(L"capture", L"dossier", cc.outdir, p);
}

/* ----- ecrans, fenetres ----- */
static BOOL CALLBACK mon_cb(HMONITOR hm, HDC dc, LPRECT r, LPARAM lp) {
    (void)dc; (void)r; (void)lp; if (nMons >= 16) return FALSE;
    MONITORINFO mi; memset(&mi, 0, sizeof mi); mi.cbSize = sizeof mi; if (!GetMonitorInfoW(hm, &mi)) return TRUE;
    mons[nMons].r = mi.rcMonitor; mons[nMons].primary = (mi.dwFlags & MONITORINFOF_PRIMARY) != 0;
    _snwprintf(mons[nMons].name, 95, L"Écran %d — %d×%d%s", nMons + 1, (int)(mi.rcMonitor.right - mi.rcMonitor.left), (int)(mi.rcMonitor.bottom - mi.rcMonitor.top),
               mons[nMons].primary ? L"  (principal)" : L"");
    nMons++; return TRUE;
}
static void mons_refresh(void) {
    nMons = 0; EnumDisplayMonitors(NULL, NULL, mon_cb, 0);
    if (capMon < 0 || capMon > nMons) { capMon = 1; for (int i = 0; i < nMons; i++) if (mons[i].primary) capMon = i + 1; if (!nMons) capMon = 0; }
}
static HRESULT dwm_attr(HWND h, DWORD a, void *v, DWORD sz) {
    static HRESULT (WINAPI *f)(HWND, DWORD, PVOID, DWORD); static int init;
    if (!init) { HMODULE d = LoadLibraryW(L"dwmapi.dll"); if (d) f = (void *)GetProcAddress(d, "DwmGetWindowAttribute"); init = 1; }
    return f ? f(h, a, v, sz) : E_FAIL;
}
static void win_rect(HWND h, RECT *r) { if (FAILED(dwm_attr(h, 9, r, sizeof *r))) GetWindowRect(h, r); }
static BOOL CALLBACK win_cb(HWND h, LPARAM lp) {
    (void)lp; if (nWl >= 48 || h == hCap || !IsWindowVisible(h) || IsIconic(h)) return TRUE;
    LONG ex = GetWindowLong(h, GWL_EXSTYLE);
    if ((ex & WS_EX_TOOLWINDOW) && !(ex & WS_EX_APPWINDOW)) return TRUE;
    if (GetWindow(h, GW_OWNER) && !(ex & WS_EX_APPWINDOW)) return TRUE;
    wchar_t t[160]; if (GetWindowTextW(h, t, 160) <= 0) return TRUE;
    DWORD cl = 0; dwm_attr(h, 14, &cl, sizeof cl); if (cl) return TRUE;
    RECT r; GetWindowRect(h, &r); if (r.right - r.left < 64 || r.bottom - r.top < 64) return TRUE;
    wl[nWl].h = h; wcsncpy(wl[nWl].t, t, 79); wl[nWl].t[79] = 0; nWl++; return TRUE;
}

static int cap_region(RECT *o, wchar_t *err) {
    if (cc.mode == CM_CAMERA) { SetRectEmpty(o); return 1; }
    RECT v, r; v.left = GetSystemMetrics(SM_XVIRTUALSCREEN); v.top = GetSystemMetrics(SM_YVIRTUALSCREEN);
    v.right = v.left + GetSystemMetrics(SM_CXVIRTUALSCREEN); v.bottom = v.top + GetSystemMetrics(SM_CYVIRTUALSCREEN);
    if (cc.mode == CM_SCREEN) { mons_refresh(); r = (capMon > 0 && capMon <= nMons) ? mons[capMon - 1].r : v; }
    else if (cc.mode == CM_ZONE) { if (!cc.hasZone) { wcscpy(err, L"Aucune zone sélectionnée."); return 0; } r = cc.zone; }
    else { if (!capWin || !IsWindow(capWin) || IsIconic(capWin)) { wcscpy(err, L"Choisissez d'abord une fenêtre (non réduite)."); return 0; } win_rect(capWin, &r); }
    if (!IntersectRect(o, &r, &v)) { wcscpy(err, L"La zone est en dehors de l'écran."); return 0; }
    o->right = o->left + ((o->right - o->left) & ~1); o->bottom = o->top + ((o->bottom - o->top) & ~1);
    if (o->right - o->left < 16 || o->bottom - o->top < 16) { wcscpy(err, L"Zone trop petite."); return 0; }
    return 1;
}

/* ----- selection d'une zone libre a la souris ----- */
static LRESULT CALLBACK ZoneProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: return 1;
    case WM_SETCURSOR: SetCursor(LoadCursor(NULL, IDC_CROSS)); return TRUE;
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps); RECT rc; GetClientRect(h, &rc);
        HDC md = CreateCompatibleDC(dc); HBITMAP bm = CreateCompatibleBitmap(dc, rc.right, rc.bottom); HGDIOBJ old = SelectObject(md, bm);
        fill(md, &rc, RGB(8, 10, 14));
        if (zoneSel.right > zoneSel.left && zoneSel.bottom > zoneSel.top) {
            RECT s = zoneSel; fill(md, &s, RGB(255, 0, 255));
            frect(md, s.left - 2, s.top - 2, s.right + 2, s.top, C_ACC); frect(md, s.left - 2, s.bottom, s.right + 2, s.bottom + 2, C_ACC);
            frect(md, s.left - 2, s.top, s.left, s.bottom, C_ACC); frect(md, s.right, s.top, s.right + 2, s.bottom, C_ACC);
            wchar_t t[60]; _snwprintf(t, 59, L"%d × %d", (int)(s.right - s.left), (int)(s.bottom - s.top)); t[59] = 0;
            RECT tr = { s.left, s.top - S(26), s.left + S(110), s.top - S(4) }; if (tr.top < 0) { tr.top = s.top + S(4); tr.bottom = tr.top + S(22); }
            fill(md, &tr, C_BAR); text(md, t, &tr, C_ACC, fUI, DT_CENTER);
        } else {
            RECT tr = rc; text(md, L"Faites glisser pour choisir la zone à capturer   ·   Échap pour annuler", &tr, RGB(235, 238, 242), fUI, DT_CENTER);
        }
        BitBlt(dc, 0, 0, rc.right, rc.bottom, md, 0, 0, SRCCOPY);
        SelectObject(md, old); DeleteObject(bm); DeleteDC(md); EndPaint(h, &ps); return 0; }
    case WM_LBUTTONDOWN: zoneA.x = GET_X_LPARAM(lp); zoneA.y = GET_Y_LPARAM(lp); zoneDrag = 1; SetCapture(h); SetRectEmpty(&zoneSel); return 0;
    case WM_MOUSEMOVE:
        if (zoneDrag) {
            int x = GET_X_LPARAM(lp), y = GET_Y_LPARAM(lp);
            zoneSel.left = min(zoneA.x, x); zoneSel.right = max(zoneA.x, x); zoneSel.top = min(zoneA.y, y); zoneSel.bottom = max(zoneA.y, y);
            InvalidateRect(h, NULL, FALSE);
        }
        return 0;
    case WM_LBUTTONUP:
        if (zoneDrag) { zoneDrag = 0; ReleaseCapture(); zoneState = (zoneSel.right - zoneSel.left >= 32 && zoneSel.bottom - zoneSel.top >= 32) ? 1 : 2; }
        return 0;
    case WM_RBUTTONDOWN: zoneState = 2; return 0;
    case WM_KEYDOWN: if (wp == VK_ESCAPE) zoneState = 2; return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}
static void cap_pick_zone(void) {
    static int reg = 0;
    if (!reg) { WNDCLASSW wc; memset(&wc, 0, sizeof wc); wc.lpfnWndProc = ZoneProc; wc.hInstance = hInst; wc.lpszClassName = L"LavZone"; wc.hCursor = LoadCursor(NULL, IDC_CROSS); RegisterClassW(&wc); reg = 1; }
    int vx = GetSystemMetrics(SM_XVIRTUALSCREEN), vy = GetSystemMetrics(SM_YVIRTUALSCREEN), vw = GetSystemMetrics(SM_CXVIRTUALSCREEN), vh = GetSystemMetrics(SM_CYVIRTUALSCREEN);
    zoneState = 0; zoneDrag = 0; SetRectEmpty(&zoneSel);
    ShowWindow(hCap, SW_HIDE);
    hZone = CreateWindowExW(WS_EX_LAYERED | WS_EX_TOPMOST | WS_EX_TOOLWINDOW, L"LavZone", L"", WS_POPUP, vx, vy, vw, vh, NULL, NULL, hInst, NULL);
    SetLayeredWindowAttributes(hZone, RGB(255, 0, 255), 130, LWA_COLORKEY | LWA_ALPHA);
    ShowWindow(hZone, SW_SHOW); SetForegroundWindow(hZone); SetFocus(hZone);
    MSG msg;
    while (!zoneState) {
        int r = GetMessage(&msg, NULL, 0, 0);
        if (r <= 0) { if (r == 0) PostQuitMessage((int)msg.wParam); break; }
        TranslateMessage(&msg); DispatchMessage(&msg);
    }
    DestroyWindow(hZone); hZone = NULL;
    if (zoneState == 1) {
        cc.zone.left = zoneSel.left + vx; cc.zone.right = zoneSel.right + vx; cc.zone.top = zoneSel.top + vy; cc.zone.bottom = zoneSel.bottom + vy;
        cc.hasZone = 1; cc.mode = CM_ZONE; cap_save();
    }
    ShowWindow(hCap, SW_SHOW); SetForegroundWindow(hCap); InvalidateRect(hCap, NULL, FALSE);
}

/* ----- audio du PC : WASAPI loopback -> tube nomme -> FFmpeg ----- */
static const GUID G_CLSID_MMDevEnum = { 0xBCDE0395, 0xE52F, 0x467C, { 0x8E, 0x3D, 0xC4, 0x57, 0x92, 0x91, 0x69, 0x2E } };
static const GUID G_IID_IMMDevEnum  = { 0xA95664D2, 0x9614, 0x4F35, { 0xA7, 0x46, 0xDE, 0x8D, 0xB6, 0x36, 0x17, 0xE6 } };
static const GUID G_IID_IAudioClient = { 0x1CB9AD4C, 0xDBFA, 0x4C32, { 0xB1, 0x78, 0xC2, 0xF5, 0x68, 0xA7, 0x03, 0xB2 } };
static const GUID G_IID_IACapture   = { 0xC8ADBD64, 0xE71E, 0x48A0, { 0xA4, 0xDE, 0x18, 0x5C, 0x39, 0x5C, 0xD3, 0x17 } };
static const GUID G_SUB_FLOAT = { 0x00000003, 0x0000, 0x0010, { 0x80, 0x00, 0x00, 0xAA, 0x00, 0x38, 0x9B, 0x71 } };
static const GUID G_SUB_PCM   = { 0x00000001, 0x0000, 0x0010, { 0x80, 0x00, 0x00, 0xAA, 0x00, 0x38, 0x9B, 0x71 } };

static int write_all(HANDLE h, const BYTE *b, DWORD n) { while (n) { DWORD w = 0; if (!WriteFile(h, b, n, &w, NULL) || !w) return 0; b += w; n -= w; } return 1; }
static int write_silence(HANDLE h, const BYTE *zero, int rate, int bpf, long long frames) {
    while (frames > 0) { long long c = frames > rate ? rate : frames; if (!write_all(h, zero, (DWORD)(c * bpf))) return 0; frames -= c; }
    return 1;
}
static long long now100(void) { static LARGE_INTEGER f; LARGE_INTEGER c; if (!f.QuadPart) QueryPerformanceFrequency(&f); QueryPerformanceCounter(&c); return (long long)((double)c.QuadPart * 1e7 / (double)f.QuadPart); }

static DWORD WINAPI audio_thread(LPVOID a) {
    (void)a;
    IMMDeviceEnumerator *en = NULL; IMMDevice *dev = NULL; IAudioClient *ac = NULL; IAudioCaptureClient *cl = NULL; WAVEFORMATEX *wf = NULL;
    BYTE *zero = NULL; int ok = 0, started = 0; HRESULT hr;
    CoInitializeEx(NULL, COINIT_MULTITHREADED);
    hr = CoCreateInstance(&G_CLSID_MMDevEnum, NULL, CLSCTX_ALL, &G_IID_IMMDevEnum, (void **)&en);
    if (SUCCEEDED(hr)) hr = IMMDeviceEnumerator_GetDefaultAudioEndpoint(en, eRender, eConsole, &dev);
    if (SUCCEEDED(hr)) hr = IMMDevice_Activate(dev, &G_IID_IAudioClient, CLSCTX_ALL, NULL, (void **)&ac);
    if (SUCCEEDED(hr)) hr = IAudioClient_GetMixFormat(ac, &wf);
    if (SUCCEEDED(hr)) {
        int isF = wf->wFormatTag == WAVE_FORMAT_IEEE_FLOAT, isP = wf->wFormatTag == WAVE_FORMAT_PCM;
        if (wf->wFormatTag == WAVE_FORMAT_EXTENSIBLE) { WAVEFORMATEXTENSIBLE *we = (WAVEFORMATEXTENSIBLE *)wf; isF = IsEqualGUID(&we->SubFormat, &G_SUB_FLOAT); isP = IsEqualGUID(&we->SubFormat, &G_SUB_PCM); }
        const wchar_t *fn = NULL;
        if (isF && wf->wBitsPerSample == 32) fn = L"f32le"; else if (isP && wf->wBitsPerSample == 16) fn = L"s16le";
        else if (isP && wf->wBitsPerSample == 24) fn = L"s24le"; else if (isP && wf->wBitsPerSample == 32) fn = L"s32le";
        if (fn) { wcscpy(aInfo.fmt, fn); aInfo.rate = (int)wf->nSamplesPerSec; aInfo.ch = wf->nChannels; aInfo.bpf = wf->nBlockAlign;
                  hr = IAudioClient_Initialize(ac, AUDCLNT_SHAREMODE_SHARED, AUDCLNT_STREAMFLAGS_LOOPBACK, 10000000, 0, wf, NULL); }
        else hr = E_FAIL;
    }
    if (SUCCEEDED(hr)) hr = IAudioClient_GetService(ac, &G_IID_IACapture, (void **)&cl);
    ok = SUCCEEDED(hr); aInitOk = ok; SetEvent(aEvInit);
    if (!ok) goto out;
    { HANDLE w2[2] = { aEvGo, evStop }; if (WaitForMultipleObjects(2, w2, FALSE, 20000) != WAIT_OBJECT_0) goto out; }
    if (!ConnectNamedPipe(aPipe, NULL) && GetLastError() != ERROR_PIPE_CONNECTED) goto out;
    if (WaitForSingleObject(evStop, 0) == WAIT_OBJECT_0) goto out;
    {
        const int rate = aInfo.rate, bpf = aInfo.bpf; const long long thr = (long long)rate * 3 / 100;
        long long t0 = now100() + (long long)cc.syncMs * 10000, sent = 0; int alive = 1;
        zero = (BYTE *)calloc((size_t)rate, (size_t)bpf); if (!zero) goto out;
        IAudioClient_Start(ac); started = 1;
        while (alive && WaitForSingleObject(evStop, 0) != WAIT_OBJECT_0) {
            UINT32 np = 0; int got = 0;
            while (alive && SUCCEEDED(IAudioCaptureClient_GetNextPacketSize(cl, &np)) && np) {
                BYTE *d = NULL; UINT32 n = 0; DWORD fl = 0; UINT64 qp = 0;
                if (FAILED(IAudioCaptureClient_GetBuffer(cl, &d, &n, &fl, NULL, &qp))) break;
                UINT32 nf = n;
                long long ex = qp ? ((long long)qp - t0) * rate / 10000000LL : sent; BYTE *p = d;
                if (ex < 0) { UINT32 sk = (UINT32)(-ex < (long long)n ? -ex : n); p += (size_t)sk * bpf; n -= sk; ex += sk; }
                if (n) {
                    if (ex > sent + thr) { if (!write_silence(aPipe, zero, rate, bpf, ex - sent)) alive = 0; else sent = ex; }
                    else if (sent > ex + thr) { UINT32 dr = (UINT32)(sent - ex < (long long)n ? sent - ex : n); p += (size_t)dr * bpf; n -= dr; }
                    if (alive && n) {
                        int w = (fl & AUDCLNT_BUFFERFLAGS_SILENT) ? write_silence(aPipe, zero, rate, bpf, n) : write_all(aPipe, p, (DWORD)n * bpf);
                        if (!w) alive = 0; else sent += n;
                    }
                }
                IAudioCaptureClient_ReleaseBuffer(cl, nf);
                got = 1;
            }
            if (!got && alive) {                      /* rien a lire (silence du PC) : on garde la ligne de temps continue */
                long long cur = (now100() - t0) * rate / 10000000LL;
                if (cur > sent + rate / 20) { if (!write_silence(aPipe, zero, rate, bpf, cur - sent)) alive = 0; else sent = cur; }
            }
            Sleep(8);
        }
    }
out:
    if (started) IAudioClient_Stop(ac);
    if (cl) IAudioCaptureClient_Release(cl);
    if (ac) IAudioClient_Release(ac);
    if (dev) IMMDevice_Release(dev);
    if (en) IMMDeviceEnumerator_Release(en);
    if (wf) CoTaskMemFree(wf);
    free(zero);
    if (aPipe) { CloseHandle(aPipe); aPipe = NULL; }
    CoUninitialize();
    return 0;
}

static void audio_stop(void) {
    if (!aThread) return;
    SetEvent(evStop);
    if (WaitForSingleObject(aThread, 600) == WAIT_TIMEOUT) {          /* peut-etre bloque dans ConnectNamedPipe */
        if (capPipeName[0]) { HANDLE c = CreateFileW(capPipeName, GENERIC_READ, 0, NULL, OPEN_EXISTING, 0, NULL); if (c != INVALID_HANDLE_VALUE) CloseHandle(c); }
        WaitForSingleObject(aThread, 2500);
    }
    CloseHandle(aThread); aThread = NULL;
}

/* ffmpeg.exe doit etre "DPI aware" pour que gdigrab capture les vrais pixels (affichage a 125 %, 150 %...) */
static void ff_dpi_shim(const wchar_t *exe) {
    HKEY k;
    if (RegCreateKeyExW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows NT\\CurrentVersion\\AppCompatFlags\\Layers", 0, NULL, 0, KEY_QUERY_VALUE | KEY_SET_VALUE, NULL, &k, NULL) != ERROR_SUCCESS) return;
    wchar_t cur[300] = L"", nv[340]; DWORD sz = sizeof cur - 2, ty = 0;
    if (RegQueryValueExW(k, exe, NULL, &ty, (BYTE *)cur, &sz) != ERROR_SUCCESS) cur[0] = 0;
    if (!wcsstr(cur, L"HIGHDPIAWARE")) {
        if (cur[0] == L'~') _snwprintf(nv, 339, L"%s HIGHDPIAWARE", cur); else wcscpy(nv, L"~ HIGHDPIAWARE");
        nv[339] = 0; RegSetValueExW(k, exe, 0, REG_SZ, (const BYTE *)nv, (DWORD)((wcslen(nv) + 1) * sizeof(wchar_t)));
    }
    RegCloseKey(k);
}

static void cap_set_status(const wchar_t *m, COLORREF c) { wcsncpy(capStatus, m, 419); capStatus[419] = 0; capStatusClr = c; if (hCap) InvalidateRect(hCap, NULL, FALSE); }

static DWORD WINAPI cap_err_thread(LPVOID a) {
    (void)a; char b[512]; DWORD n;
    while (ReadFile(capErrR, b, sizeof b, &n, NULL) && n) {
        EnterCriticalSection(&csErr);
        size_t l = strlen(capErr);
        if (l + n >= sizeof capErr) { size_t drop = l + n - (sizeof capErr - 1); if (drop > l) drop = l; memmove(capErr, capErr + drop, l - drop + 1); l -= drop; }
        if (n < sizeof capErr - 1 - l) { memcpy(capErr + l, b, n); capErr[l + n] = 0; }
        LeaveCriticalSection(&csErr);
    }
    return 0;
}

#define CAM_PORT() (20000 + (int)(GetCurrentProcessId() % 20000))
static void cam_play(const char *url, const char *lavf, const wchar_t *title) {     /* lit un flux de faible latence dans le lecteur */
    if (!mpv) return;
    p_set_property_string(mpv, "demuxer-lavf-o", lavf); p_set_property_string(mpv, "untimed", "yes"); p_set_property_string(mpv, "cache", "no");
    chanTitle[0] = 0; cmd("loadfile", url, "replace", NULL); p_set_property_string(mpv, "pause", "no");
    if (hMain) { if (IsIconic(hMain)) ShowWindow(hMain, SW_RESTORE); SetWindowTextW(hMain, title); }
}
static void cam_preview_stop(void) {
    if (!camPrev) return;
    camPrev = 0; cmd("stop", NULL, NULL, NULL); playing = 0; viz_update(1); do_layout(); gPos = gDur = -1; nAud = nSub = 0; vidLabel[0] = 0;
    InvalidateRect(hVideo, NULL, TRUE); SetWindowTextW(hMain, L"Lecteur A/V");
}
static void cam_preview_start(int status) {              /* apercu direct de la camera (DirectShow) dans la fenetre du lecteur */
    if (capRunning || !camDev[0] || capQuit) return;
    char n[400], url[500], lf[160], sz[24] = ""; w8(camDev, n, sizeof n);
    if (camSize) w8(CAM_SZ[camSize], sz, sizeof sz);
    snprintf(url, sizeof url, "av://dshow:video=%s", n);
    snprintf(lf, sizeof lf, "rtbufsize=32M%s%s", sz[0] ? ",video_size=" : "", sz);
    cam_play(url, lf, L"Aperçu caméra — Lecteur A/V"); camPrev = 1;
    if (status) cap_set_status(L"Aperçu de la caméra dans le lecteur. Cliquez sur Enregistrer pour filmer.", C_ACC);
}
static void cam_preview_udp(void) {                      /* pendant l'enregistrement : FFmpeg renvoie un flux d'apercu en local */
    char url[100]; snprintf(url, sizeof url, "udp://127.0.0.1:%d?fifo_size=1000000&overrun_nonfatal=1", CAM_PORT());
    cam_play(url, "fflags=+nobuffer,analyzeduration=300000,probesize=200000", L"Caméra (enregistrement) — Lecteur A/V"); camPrev = 2;
}

static void cap_free_events(void) {
    if (aEvInit) { CloseHandle(aEvInit); aEvInit = NULL; } if (aEvGo) { CloseHandle(aEvGo); aEvGo = NULL; } if (evStop) { CloseHandle(evStop); evStop = NULL; }
}

static void cap_start(void) {
    wchar_t err[200] = L"", ffp[MAX_PATH], cl[4000], ain[420] = L"", aout[120] = L"-an ";
    RECT rg; int useAudio = cc.audio;
    if (!csInit) { InitializeCriticalSection(&csErr); csInit = 1; }
    if (!ff_present()) { cap_set_status(L"FFmpeg introuvable dans le dossier codec (Paramètres > FFmpeg).", C_RED); return; }
    if (cc.mode == CM_CAMERA && !camDev[0]) { cap_set_status(L"Choisissez d'abord une caméra.", C_RED); return; }
    if (!cap_region(&rg, err)) { cap_set_status(err, C_RED); return; }
    if (!dir_exists(cc.outdir) && !CreateDirectoryW(cc.outdir, NULL)) desktop_dir(cc.outdir);
    int fresh = !capPaused;
    if (fresh) {
        SYSTEMTIME st; GetLocalTime(&st); nSeg = 0; capAccum = 0; capLast[0] = 0;
        _snwprintf(capFinal, MAX_PATH - 1, L"%s\\Capture_%04d-%02d-%02d_%02d-%02d-%02d.%s", cc.outdir, st.wYear, st.wMonth, st.wDay, st.wHour, st.wMinute, st.wSecond, cc.fmt ? L"mp4" : L"mkv");
        capFinal[MAX_PATH - 1] = 0;
    }
    { wchar_t bs[MAX_PATH]; wcscpy(bs, capFinal); wchar_t *dt = wcsrchr(bs, L'.'); if (dt) *dt = 0;
      _snwprintf(capCurOut, MAX_PATH - 1, L"%s_p%02d.%s", bs, nSeg + 1, cc.fmt ? L"mp4" : L"mkv"); capCurOut[MAX_PATH - 1] = 0; }
    aEvInit = CreateEventW(NULL, TRUE, FALSE, NULL); aEvGo = CreateEventW(NULL, TRUE, FALSE, NULL); evStop = CreateEventW(NULL, TRUE, FALSE, NULL);
    capPipeName[0] = 0; aInitOk = 0;
    if (useAudio) {
        _snwprintf(capPipeName, 79, L"\\\\.\\pipe\\lav_audio_%lu_%lu", GetCurrentProcessId(), GetTickCount());
        aPipe = CreateNamedPipeW(capPipeName, PIPE_ACCESS_OUTBOUND, PIPE_TYPE_BYTE | PIPE_WAIT, 1, 1 << 22, 0, 0, NULL);
        if (aPipe == INVALID_HANDLE_VALUE) { aPipe = NULL; useAudio = 0; }
        else {
            aThread = CreateThread(NULL, 0, audio_thread, NULL, 0, NULL);
            WaitForSingleObject(aEvInit, 6000);
            if (!aInitOk) {
                SetEvent(evStop); WaitForSingleObject(aThread, 3000); CloseHandle(aThread); aThread = NULL;
                if (MessageBoxW(hCap, L"Le flux audio du PC est indisponible.\n\nEnregistrer la vidéo sans le son ?", L"Capture", MB_YESNO | MB_ICONQUESTION) != IDYES) { cap_free_events(); return; }
                useAudio = 0; capPipeName[0] = 0;
            }
        }
    }
    static const wchar_t *PRE[4] = { L"ultrafast", L"superfast", L"veryfast", L"faster" };
    if (cc.mode == CM_CAMERA && camPrev) { cam_preview_stop(); Sleep(400); }     /* la camera DirectShow ne peut pas etre ouverte deux fois : on libere l'apercu direct */
    if (useAudio) {
        _snwprintf(ain, 419, L"-f %s -ar %d -ac %d -i %s ", aInfo.fmt, aInfo.rate, aInfo.ch, capPipeName); ain[419] = 0;
        _snwprintf(aout, 119, L"-c:a aac -b:a %dk -ac 2 -ar 48000 ", cc.abr); aout[119] = 0;
    }
    ff_path(ffp); ff_dpi_shim(ffp);
    wchar_t vin[1500], vf[80] = L"";
    if (cc.mode == CM_CAMERA) {
        wcscpy(vf, L"-vf scale=trunc(iw/2)*2:trunc(ih/2)*2 ");                                 /* dimensions paires pour yuv420p */
        _snwprintf(vin, 1499, L"-f dshow -rtbufsize 256M -framerate %d %s%s%s-i video=\"%s\" ", cc.fps,
                   camSize ? L"-video_size " : L"", camSize ? CAM_SZ[camSize] : L"", camSize ? L" " : L"", camDev);
    } else
        _snwprintf(vin, 1499, L"-f gdigrab -framerate %d -draw_mouse %d -offset_x %d -offset_y %d -video_size %dx%d -rtbufsize 256M -i desktop ",
                   cc.fps, cc.cursor ? 1 : 0, (int)rg.left, (int)rg.top, (int)(rg.right - rg.left), (int)(rg.bottom - rg.top));
    vin[1499] = 0;
    wchar_t pv[400] = L"";
    if (cc.mode == CM_CAMERA) _snwprintf(pv, 399, L" -map %d:v -an -vf scale=640:-2 -pix_fmt yuv420p -r 15 -c:v mpeg2video -q:v 6 -g 15 -bf 0 -f mpegts \"udp://127.0.0.1:%d?pkt_size=1316\"", useAudio ? 1 : 0, CAM_PORT());   /* 2e sortie : apercu pour le lecteur */
    pv[399] = 0;
    _snwprintf(cl, 3999,
        L"\"%s\" -hide_banner -y -loglevel warning -nostats %s%s"
        L"-map %d:v %s%s-c:v libx265 -preset %s -crf %d -pix_fmt yuv420p -x265-params log-level=error %s-fps_mode cfr -r %d %s\"%s\"%s",
        ffp, ain, vin, useAudio ? 1 : 0, useAudio ? L"-map 0:a " : L"", vf, PRE[cc.speed], cc.crf, cc.fmt ? L"-tag:v hvc1 " : L"", cc.fps, aout, capCurOut, pv);
    cl[3999] = 0;
    SECURITY_ATTRIBUTES sa = { sizeof sa, NULL, TRUE }; HANDLE inR = NULL, inW = NULL, erR = NULL, erW = NULL;
    if (!CreatePipe(&inR, &inW, &sa, 0) || !CreatePipe(&erR, &erW, &sa, 0)) { cap_set_status(L"Impossible de créer les tubes de communication.", C_RED); audio_stop(); cap_free_events(); return; }
    SetHandleInformation(inW, HANDLE_FLAG_INHERIT, 0); SetHandleInformation(erR, HANDLE_FLAG_INHERIT, 0);
    STARTUPINFOW si; memset(&si, 0, sizeof si); si.cb = sizeof si; si.dwFlags = STARTF_USESTDHANDLES; si.hStdInput = inR; si.hStdOutput = erW; si.hStdError = erW;
    PROCESS_INFORMATION pi; memset(&pi, 0, sizeof pi);
    BOOL ok = CreateProcessW(NULL, cl, NULL, NULL, TRUE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi);
    CloseHandle(inR); CloseHandle(erW);
    if (!ok) { CloseHandle(inW); CloseHandle(erR); audio_stop(); cap_free_events(); cap_set_status(L"Impossible de lancer FFmpeg.", C_RED); return; }
    CloseHandle(pi.hThread); capProc = pi.hProcess; capIn = inW; capErrR = erR; capErr[0] = 0;
    if (cc.mode == CM_CAMERA) cam_preview_udp();
    capErrThr = CreateThread(NULL, 0, cap_err_thread, NULL, 0, NULL);
    if (useAudio) SetEvent(aEvGo);
    capRunning = 1; capPaused = 0; capPausing = 0; capStopping = 0; capT0 = GetTickCount();
    cap_set_status(L"● Enregistrement en cours…", C_RED);
    (void)fresh;
    if (!SetWindowDisplayAffinity(hCap, 0x11)) SetWindowDisplayAffinity(hCap, 1);                          /* hors capture (Win10 2004+) ; sinon zone noire a la place, jamais masquee a l'ecran */
    if (cc.mode == CM_ZONE || cc.mode == CM_WINDOW) frame_show(&rg); else frame_hide();                    /* cadre orange = zone enregistree */
    cap_apply_size();
    SetTimer(hCap, 2, 500, NULL); inval();
}

static DWORD WINAPI cap_stop_thread(LPVOID a) {
    (void)a; DWORD w;
    if (capIn) WriteFile(capIn, "q", 1, &w, NULL);                        /* arret propre : FFmpeg termine le fichier */
    audio_stop();
    if (WaitForSingleObject(capProc, 30000) != WAIT_OBJECT_0) TerminateProcess(capProc, 1);
    if (hCap) PostMessage(hCap, WM_CAP_DONE, 0, 0);
    return 0;
}
static void cap_stop(void) {
    if (!capRunning || capStopping) return;
    capStopping = 1; cap_set_status(L"Finalisation du fichier…", C_ACC);
    capStopThr = CreateThread(NULL, 0, cap_stop_thread, NULL, 0, NULL);
}

static int cap_concat(void) {                       /* assemble les parties (sans re-encodage) */
    wchar_t lp[MAX_PATH + 8], ffp[MAX_PATH], cl[1190]; char out[2000];
    _snwprintf(lp, MAX_PATH + 7, L"%s.liste.txt", capFinal); lp[MAX_PATH + 7] = 0;
    HANDLE h = CreateFileW(lp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, 0, NULL); if (h == INVALID_HANDLE_VALUE) return 0;
    for (int k = 0; k < nSeg; k++) {
        char u[MAX_PATH * 3], l[MAX_PATH * 3 + 40]; w8(segF[k], u, sizeof u);
        for (char *q = u; *q; q++) if (*q == '\\') *q = '/';
        int n = snprintf(l, sizeof l, "file '%s'\r\n", u); DWORD w; WriteFile(h, l, n, &w, NULL);
    }
    CloseHandle(h); ff_path(ffp);
    _snwprintf(cl, 1189, L"\"%s\" -hide_banner -y -loglevel error -f concat -safe 0 -i \"%s\" -c copy %s\"%s\"", ffp, lp, cc.fmt ? L"-tag:v hvc1 " : L"", capFinal); cl[1189] = 0;
    int ec = run_capture(cl, out, sizeof out, 900000); DeleteFileW(lp);
    WIN32_FILE_ATTRIBUTE_DATA fa; int ok = ec == 0 && GetFileAttributesExW(capFinal, GetFileExInfoStandard, &fa) && (fa.nFileSizeHigh || fa.nFileSizeLow > 2048);
    if (ok) for (int k = 0; k < nSeg; k++) DeleteFileW(segF[k]);
    return ok;
}

static void cap_finalize(const wchar_t *errm) {      /* fin de session : renomme / assemble les parties et remet la fenetre en grand */
    capPaused = 0; capPausing = 0;
    if (nSeg == 0) { if (errm && errm[0]) cap_set_status(errm, C_RED); else cap_set_status(L"Aucun enregistrement.", C_DIM); }
    else {
        int ok; wchar_t m[420];
        if (nSeg == 1) ok = MoveFileExW(segF[0], capFinal, MOVEFILE_REPLACE_EXISTING | MOVEFILE_COPY_ALLOWED) != 0;
        else { cap_set_status(L"Assemblage des parties…", C_ACC); if (hCap) { InvalidateRect(hCap, NULL, FALSE); UpdateWindow(hCap); } ok = cap_concat(); }
        if (ok) {
            WIN32_FILE_ATTRIBUTE_DATA fa; double mo = 0; if (GetFileAttributesExW(capFinal, GetFileExInfoStandard, &fa)) mo = (fa.nFileSizeHigh * 4294967296.0 + fa.nFileSizeLow) / 1048576.0;
            const wchar_t *nm = wcsrchr(capFinal, L'\\'); nm = nm ? nm + 1 : capFinal;
            wcscpy(capLast, capFinal); _snwprintf(m, 419, L"✔ Enregistré : %s   (%.1f Mo)", nm, mo); m[419] = 0; cap_set_status(m, RGB(60, 200, 90));
        } else {
            wcscpy(capLast, segF[0]);
            cap_set_status(nSeg == 1 ? L"Impossible de renommer le fichier : il est conservé sous son nom de partie (_p01)." : L"Assemblage impossible : les parties (_p01, _p02…) sont conservées dans le dossier de sortie.", C_RED);
        }
    }
    nSeg = 0; capAccum = 0; frame_hide();
    if (hCap) { SetWindowDisplayAffinity(hCap, 0); cap_apply_size(); InvalidateRect(hCap, NULL, FALSE); }
    if (camPrev == 2) cam_preview_stop();
    if (hCap && !capCloseAfter && !capQuit && cc.mode == CM_CAMERA) cam_preview_start(0);   /* retour a l'apercu direct */
    inval();
}

static void cap_finish(int fromError) {
    audio_stop();
    if (capIn) { CloseHandle(capIn); capIn = NULL; }
    if (capErrThr) { WaitForSingleObject(capErrThr, 1500); CloseHandle(capErrThr); capErrThr = NULL; }
    if (capErrR) { CloseHandle(capErrR); capErrR = NULL; }
    DWORD ec = 0; if (capProc) { GetExitCodeProcess(capProc, &ec); CloseHandle(capProc); capProc = NULL; }
    cap_free_events();
    int stopped = capStopping;
    if (hCap) KillTimer(hCap, 2);
    capAccum += GetTickCount() - capT0;
    capRunning = 0; capStopping = 0;
    WIN32_FILE_ATTRIBUTE_DATA fa; int has = GetFileAttributesExW(capCurOut, GetFileExInfoStandard, &fa) && (fa.nFileSizeHigh || fa.nFileSizeLow > 2048);
    int segOk = has && (stopped || ec == 0); wchar_t m[420] = L"";
    if (segOk) { if (nSeg < 60) wcscpy(segF[nSeg++], capCurOut); }
    else {
        wchar_t e[400] = L""; char tail[360];
        EnterCriticalSection(&csErr); { size_t l = strlen(capErr); const char *p = capErr + (l > 340 ? l - 340 : 0); strncpy(tail, p, 359); tail[359] = 0; } LeaveCriticalSection(&csErr);
        for (char *q = tail; *q; q++) if (*q == '\r' || *q == '\n') *q = ' ';
        u8w(tail, e, 400);
        if (e[0]) _snwprintf(m, 419, L"FFmpeg s'est arrêté : %s", e); else _snwprintf(m, 419, L"FFmpeg s'est arrêté (code %lu).", ec);
        m[419] = 0; (void)fromError;
    }
    if (capPausing && segOk && !capCloseAfter && !capQuit) {          /* mise en pause : la partie est fermee, la session reste ouverte */
        capPausing = 0; capPaused = 1;
        if (camPrev == 2) cam_preview_stop();
        cap_set_status(L"⏸ En pause — cliquez sur « Reprendre » pour continuer, ou sur « Arrêter » pour terminer.", C_ACC);
        if (hCap) InvalidateRect(hCap, NULL, FALSE);
        inval(); return;
    }
    cap_finalize(m);
}

static void cap_shutdown(void) {              /* fermeture du lecteur pendant un enregistrement : on termine proprement le fichier */
    capQuit = 1; capPausing = 0;
    if (capPaused && !capRunning) { cap_finalize(NULL); return; }
    if (!capRunning || !capProc) return;
    if (capStopThr) WaitForSingleObject(capStopThr, 35000);
    else { DWORD w; if (capIn) WriteFile(capIn, "q", 1, &w, NULL); capStopping = 1; audio_stop(); if (WaitForSingleObject(capProc, 30000) != WAIT_OBJECT_0) TerminateProcess(capProc, 1); }
    if (capRunning) cap_finish(0);
}

/* ----- fenetre de capture (dessinee a la main, style du lecteur) ----- */
enum { R_M0, R_M1, R_M2, R_M3, R_TARGET, R_ZONE, R_S0, R_S1, R_S2, R_S3, R_AUD, R_CUR, R_MKV, R_MP4, R_OUT, R_BROWSE, R_DESK, R_REC, R_OPEN, R_PLAY, R_CLOSE, R_PAUSE, R_N };
static RECT capR[R_N];
#define CAP_W 640
#define CAP_H 568
#define CAP_CW 236
#define CAP_CH 46
/* ----- cadre orange autour de la zone / fenetre enregistree (dessine a l'exterieur : jamais dans la video) ----- */
static HWND hFrame;
static LRESULT CALLBACK FrameProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    if (m == WM_NCHITTEST) return HTTRANSPARENT;                       /* les clics traversent le cadre */
    if (m == WM_MOUSEACTIVATE) return MA_NOACTIVATE;
    return DefWindowProc(h, m, wp, lp);
}
static void frame_hide(void) { if (hFrame) ShowWindow(hFrame, SW_HIDE); }
static void frame_show(const RECT *z) {
    static int reg = 0; int t = S(4);
    if (!reg) { WNDCLASSW wc; memset(&wc, 0, sizeof wc); wc.lpfnWndProc = FrameProc; wc.hInstance = hInst; wc.lpszClassName = L"LavFrame"; wc.hbrBackground = CreateSolidBrush(RGB(255, 140, 0)); RegisterClassW(&wc); reg = 1; }
    int w = (int)(z->right - z->left) + 2 * t, h = (int)(z->bottom - z->top) + 2 * t, x = (int)z->left - t, y = (int)z->top - t;
    if (!hFrame) hFrame = CreateWindowExW(WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE, L"LavFrame", NULL, WS_POPUP, x, y, w, h, NULL, NULL, hInst, NULL);
    if (!hFrame) return;
    HRGN o = CreateRectRgn(0, 0, w, h), in = CreateRectRgn(t, t, w - t, h - t); CombineRgn(o, o, in, RGN_DIFF); DeleteObject(in);
    SetWindowRgn(hFrame, o, TRUE);                                     /* la fenetre prend la forme d'un simple cadre */
    SetWindowDisplayAffinity(hFrame, 0x11);
    SetWindowPos(hFrame, HWND_TOPMOST, x, y, w, h, SWP_NOACTIVATE | SWP_SHOWWINDOW);
}
static void cap_do_pause(void) {
    if (capPaused) cap_start();
    else if (capRunning && !capStopping && !capPausing) { capPausing = 1; cap_stop(); cap_set_status(L"Mise en pause…", C_ACC); }
}
static void cap_do_stop(void) { if (capPaused) cap_finalize(NULL); else if (capRunning) cap_stop(); }
/* ----- infobulles des boutons du controleur ----- */
static HWND hTip; static int capPosSet;
#define TIPSZ ((UINT)offsetof(TOOLINFOW, lpReserved))
static void tip_init(void) {
    if (hTip || !hCap) return;
    hTip = CreateWindowExW(WS_EX_TOPMOST, TOOLTIPS_CLASSW, NULL, WS_POPUP | TTS_NOPREFIX | TTS_ALWAYSTIP, CW_USEDEFAULT, CW_USEDEFAULT, CW_USEDEFAULT, CW_USEDEFAULT, hCap, NULL, hInst, NULL);
    if (!hTip) return;
    SendMessage(hTip, TTM_SETMAXTIPWIDTH, 0, 300); SendMessage(hTip, TTM_SETDELAYTIME, TTDT_INITIAL, 350);
    for (int k = 0; k < 2; k++) {
        TOOLINFOW ti; memset(&ti, 0, sizeof ti); ti.cbSize = TIPSZ; ti.uFlags = TTF_SUBCLASS; ti.hwnd = hCap; ti.uId = k == 0 ? R_PAUSE : R_REC; ti.lpszText = LPSTR_TEXTCALLBACKW;
        SetRect(&ti.rect, 0, 0, 0, 0); SendMessage(hTip, TTM_ADDTOOLW, 0, (LPARAM)&ti);
    }
}
static void tip_rects(void) {                       /* appele a chaque mise en page : les zones suivent les boutons (vides hors enregistrement) */
    if (!hTip) tip_init(); if (!hTip) return;
    for (int k = 0; k < 2; k++) {
        TOOLINFOW ti; memset(&ti, 0, sizeof ti); ti.cbSize = TIPSZ; ti.hwnd = hCap; ti.uId = k == 0 ? R_PAUSE : R_REC;
        ti.rect = (capRunning || capPaused) ? capR[ti.uId] : (RECT){ 0, 0, 0, 0 }; SendMessage(hTip, TTM_NEWTOOLRECTW, 0, (LPARAM)&ti);
    }
}
static const wchar_t *tip_text(int id) {
    if (id == R_PAUSE) return capPaused ? L"Reprendre l'enregistrement" : L"Mettre l'enregistrement en pause";
    if (id == R_REC) return capPaused ? L"Terminer et enregistrer le fichier" : L"Arrêter l'enregistrement";
    return L"";
}
static void cap_apply_size(void) {                 /* fenetre complete, ou barre de controle compacte (temps + pause/reprise + arret) pendant l'enregistrement */
    if (!hCap) return;
    int comp = capRunning || capPaused, cw = comp ? S(CAP_CW) : S(CAP_W), ch = comp ? S(CAP_CH) : S(CAP_H);
    if (!comp) frame_hide();
    if (IsIconic(hCap)) ShowWindow(hCap, SW_RESTORE);
    RECT r = { 0, 0, cw, ch }; AdjustWindowRectEx(&r, (DWORD)GetWindowLongPtr(hCap, GWL_STYLE), FALSE, 0);
    RECT wr; GetWindowRect(hCap, &wr); int w = r.right - r.left, h = r.bottom - r.top, x = wr.left, y = wr.top;
    MONITORINFO mi = { sizeof mi }; int haveMi = GetMonitorInfo(MonitorFromWindow(hMain, MONITOR_DEFAULTTONEAREST), &mi);
    if (comp && !capPosSet && hMain && !IsIconic(hMain)) {          /* par defaut : sous la fenetre principale, a gauche (sinon a l'interieur, en bas a gauche) */
        RECT mr; GetWindowRect(hMain, &mr); x = mr.left; y = mr.bottom;
        if (haveMi && y + h > mi.rcWork.bottom) y = mr.bottom - h - S(8);
    }
    if (comp) capPosSet = 1; else capPosSet = 0;
    if (haveMi) {
        if (x + w > mi.rcWork.right) x = mi.rcWork.right - w; if (y + h > mi.rcWork.bottom) y = mi.rcWork.bottom - h;
        if (x < mi.rcWork.left) x = mi.rcWork.left; if (y < mi.rcWork.top) y = mi.rcWork.top; }
    SetWindowPos(hCap, comp ? HWND_TOPMOST : HWND_NOTOPMOST, x, y, w, h, SWP_NOACTIVATE | SWP_SHOWWINDOW);
    InvalidateRect(hCap, NULL, FALSE);
}

static const struct { const wchar_t *name; int lo, hi, step, inv; } SLD[4] = {
    { L"Qualité vidéo (x265)", 18, 34, 1, 1 }, { L"Images par seconde", 10, 60, 5, 0 },
    { L"Qualité audio (AAC)", 64, 320, 16, 0 }, { L"Vitesse d'encodage", 0, 3, 1, 0 } };
static int *sld_val(int k) { return k == 0 ? &cc.crf : k == 1 ? &cc.fps : k == 2 ? &cc.abr : &cc.speed; }
static void sld_text(int k, wchar_t *o) {
    int v = *sld_val(k);
    if (k == 0) { const wchar_t *q = v <= 20 ? L"Très haute" : v <= 24 ? L"Haute" : v <= 28 ? L"Standard" : v <= 31 ? L"Économique" : L"Légère"; _snwprintf(o, 59, L"%s · CRF %d", q, v); }
    else if (k == 1) _snwprintf(o, 59, L"%d i/s", v);
    else if (k == 2) _snwprintf(o, 59, L"%d kb/s", v);
    else { static const wchar_t *n[4] = { L"Ultra-rapide · CPU faible", L"Rapide", L"Équilibré", L"Qualité · CPU élevé" }; wcscpy(o, n[v]); }
    o[59] = 0;
}
static void sld_set(int k, int x) {
    RECT r = capR[R_S0 + k]; double f = (double)(x - r.left) / (double)(r.right - r.left); if (f < 0) f = 0; if (f > 1) f = 1;
    if (SLD[k].inv) f = 1 - f;
    int st = SLD[k].step, v = SLD[k].lo + (int)(f * (SLD[k].hi - SLD[k].lo) + st / 2.0); v = SLD[k].lo + (v - SLD[k].lo) / st * st;
    *sld_val(k) = clampi(v, SLD[k].lo, SLD[k].hi);
}

static void cap_layout(void) {
    if (capRunning || capPaused) {                    /* mode compact : temps + [pause/reprise] [arret], icones seules */
        RECT cr; GetClientRect(hCap, &cr); for (int i = 0; i < R_N; i++) SetRectEmpty(&capR[i]);
        int bw = S(34), bh = S(30), y = (cr.bottom - bh) / 2, g = S(4), p = S(8);
        SetRect(&capR[R_REC], cr.right - p - bw, y, cr.right - p, y + bh); SetRect(&capR[R_PAUSE], capR[R_REC].left - g - bw, y, capR[R_REC].left - g, y + bh);
        tip_rects(); return;
    }
    int W = S(CAP_W), pad = S(22), g = S(6), x0 = pad, x1 = W - pad, y, tw = (x1 - x0 - 3 * g) / 4;
    for (int i = 0; i < 4; i++) SetRect(&capR[R_M0 + i], x0 + i * (tw + g), S(38), x0 + i * (tw + g) + tw, S(74));
    y = S(84);
    if (cc.mode == CM_ZONE) { SetRect(&capR[R_TARGET], x0, y, x1 - S(156), y + S(34)); SetRect(&capR[R_ZONE], x1 - S(150), y, x1, y + S(34)); }
    else { SetRect(&capR[R_TARGET], x0, y, x1, y + S(34)); SetRectEmpty(&capR[R_ZONE]); }
    for (int k = 0; k < 4; k++) { int yy = S(158) + k * S(40); SetRect(&capR[R_S0 + k], x0 + S(190), yy + S(10), x1 - S(176), yy + S(26)); }
    int ow = (x1 - x0 - 3 * g) / 4; y = S(330);
    for (int i = 0; i < 4; i++) SetRect(&capR[R_AUD + i], x0 + i * (ow + g), y, x0 + i * (ow + g) + ow, y + S(34));
    y = S(402); SetRect(&capR[R_DESK], x1 - S(76), y, x1, y + S(34)); SetRect(&capR[R_BROWSE], capR[R_DESK].left - g - S(104), y, capR[R_DESK].left - g, y + S(34));
    SetRect(&capR[R_OUT], x0, y, capR[R_BROWSE].left - g, y + S(34));
    y = S(512); SetRect(&capR[R_REC], x0, y, x0 + S(210), y + S(40)); SetRect(&capR[R_CLOSE], x1 - S(110), y, x1, y + S(40));
    if (capLast[0] && !capRunning) { SetRect(&capR[R_PLAY], capR[R_CLOSE].left - g - S(90), y, capR[R_CLOSE].left - g, y + S(40)); SetRect(&capR[R_OPEN], capR[R_PLAY].left - g - S(150), y, capR[R_PLAY].left - g, y + S(40)); }
    else { SetRectEmpty(&capR[R_PLAY]); SetRectEmpty(&capR[R_OPEN]); }
    tip_rects();
}
static int cap_hit(int x, int y) {
    POINT p = { x, y };
    for (int i = 0; i < R_N; i++) {
        RECT r = capR[i]; if (IsRectEmpty(&r)) continue;
        if (i >= R_S0 && i <= R_S3) InflateRect(&r, S(8), S(8));
        if (PtInRect(&r, p)) return i;
    }
    return -1;
}
static int cap_target_text(wchar_t *o) {                  /* renvoie 1 si c'est un texte d'invite (grise) */
    if (cc.mode == CM_SCREEN) { if (capMon <= 0 || capMon > nMons) wcscpy(o, L"Tous les écrans (bureau complet)"); else wcscpy(o, mons[capMon - 1].name); return 0; }
    if (cc.mode == CM_ZONE) {
        if (!cc.hasZone) { wcscpy(o, L"Aucune zone — cliquez sur « Choisir la zone… »"); return 1; }
        _snwprintf(o, 199, L"Zone : %d × %d px   à (%d, %d)", (int)(cc.zone.right - cc.zone.left), (int)(cc.zone.bottom - cc.zone.top), (int)cc.zone.left, (int)cc.zone.top); o[199] = 0; return 0;
    }
    if (cc.mode == CM_CAMERA) {
        if (!camDev[0]) { wcscpy(o, L"Choisir une caméra…"); return 1; } _snwprintf(o, 199, L"Caméra : %s", camDev); o[199] = 0; return 0;
    }
    if (capWin && IsWindow(capWin)) { GetWindowTextW(capWin, o, 190); return 0; }
    wcscpy(o, L"Choisir une fenêtre…"); return 1;
}

static void cap_tog(HDC dc, int id, const wchar_t *t, int on, int check, int dis) {
    RECT r = capR[id]; int hv = capHover == id && !dis;
    fill(dc, &r, hv ? C_TROU : (on && !check ? C_TROU : C_HOT));
    if (on && !check) frect(dc, r.left, r.bottom - 2, r.right, r.bottom, dis ? C_DIM : C_ACC);
    RECT x = r; COLORREF tc = dis ? C_DIM : (on && !check ? C_ACC : C_FG);
    if (check) {
        int bx = r.left + S(12), by = (r.top + r.bottom) / 2; frect(dc, bx, by - S(7), bx + S(14), by + S(7), on ? (dis ? C_DIM : C_ACC) : C_TROU);
        if (on) { HPEN pn = CreatePen(PS_SOLID, S(2), C_BG), op = SelectObject(dc, pn); MoveToEx(dc, bx + S(3), by, NULL); LineTo(dc, bx + S(6), by + S(3)); LineTo(dc, bx + S(11), by - S(3)); SelectObject(dc, op); DeleteObject(pn); }
        x.left = bx + S(22); text(dc, t, &x, tc, fUI, DT_LEFT);
    } else text(dc, t, &x, tc, fUI, DT_CENTER);
}
static void cap_chip(HDC dc, int id, const wchar_t *t, int dim, int dis, int arrow) {
    RECT r = capR[id]; fill(dc, &r, capHover == id && !dis ? C_TROU : C_HOT);
    RECT x = r; x.left += S(10); x.right -= arrow ? S(26) : S(10); text(dc, t, &x, (dim || dis) ? C_DIM : C_FG, fUI, DT_LEFT | DT_END_ELLIPSIS);
    if (arrow) { int cx = r.right - S(14), cy = (r.top + r.bottom) / 2; POINT p[3] = { { cx - S(4), cy - S(2) }, { cx + S(4), cy - S(2) }, { cx, cy + S(3) } }; poly(dc, p, 3, dis ? C_DIM : C_ACC); }
}

static void cap_paint(HDC dc, int W, int H) {
    RECT all = { 0, 0, W, H }; fill(dc, &all, C_BAR); cap_layout();
    if (capRunning || capPaused) {
        wchar_t s1[80]; DWORD e = (capAccum + (capRunning ? GetTickCount() - capT0 : 0)) / 1000; int busyb = capStopping || capPausing;
        if (capStopping && !capPausing) wcscpy(s1, L"Finalisation…"); else if (capPausing) wcscpy(s1, L"Pause…");
        else _snwprintf(s1, 79, L"%s %02lu:%02lu:%02lu", capRunning ? L"●" : L"⏸", e / 3600, (e / 60) % 60, e % 60);
        s1[79] = 0; RECT tr = { S(10), 0, capR[R_PAUSE].left - S(4), H }; text(dc, s1, &tr, capRunning && !busyb ? C_RED : C_ACC, fUI, DT_LEFT);
        { RECT r = capR[R_PAUSE]; fill(dc, &r, capHover == R_PAUSE && !busyb ? C_TROU : C_HOT); frect(dc, r.left, r.bottom - 2, r.right, r.bottom, busyb ? C_DIM : C_ACC);
          int cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2; COLORREF ic = busyb ? C_DIM : C_ACC;
          if (capRunning) { frect(dc, cx - S(6), cy - S(7), cx - S(2), cy + S(7), ic); frect(dc, cx + S(2), cy - S(7), cx + S(6), cy + S(7), ic); }
          else { POINT p3[3] = { { cx - S(4), cy - S(8) }, { cx - S(4), cy + S(8) }, { cx + S(8), cy } }; poly(dc, p3, 3, ic); } }
        { RECT r = capR[R_REC]; int dis = capStopping; fill(dc, &r, capHover == R_REC && !dis ? C_TROU : C_HOT); frect(dc, r.left, r.bottom - 2, r.right, r.bottom, dis ? C_DIM : C_RED);
          int cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2; frect(dc, cx - S(6), cy - S(6), cx + S(6), cy + S(6), dis ? C_DIM : C_RED); }
        return;
    }
    int busy = capRunning, pad = S(22); RECT t; wchar_t b[260];
    SetRect(&t, pad, S(14), W - pad, S(34)); text(dc, L"SOURCE", &t, C_DIM, fSmall, DT_LEFT);
    const wchar_t *mn[4] = { L"Écran", L"Zone libre", L"Fenêtre", L"Caméra" };
    for (int i = 0; i < 4; i++) cap_tog(dc, R_M0 + i, mn[i], cc.mode == i, 0, busy);
    int dim = cap_target_text(b);
    if (cc.mode == CM_ZONE) { cap_chip(dc, R_TARGET, b, dim, busy, 0); cap_tog(dc, R_ZONE, L"Choisir la zone…", 0, 0, busy); }
    else cap_chip(dc, R_TARGET, b, dim, busy, 1);
    SetRect(&t, pad, S(134), W - pad, S(154)); text(dc, L"QUALITÉ", &t, C_DIM, fSmall, DT_LEFT);
    for (int k = 0; k < 4; k++) {
        RECT tr = capR[R_S0 + k]; int cy = (tr.top + tr.bottom) / 2; RECT nl = { pad, cy - S(12), pad + S(184), cy + S(12) }, vl = { tr.right + S(14), cy - S(12), W - pad, cy + S(12) };
        text(dc, SLD[k].name, &nl, busy ? C_DIM : C_FG, fUI, DT_LEFT);
        double f = (double)(*sld_val(k) - SLD[k].lo) / (double)(SLD[k].hi - SLD[k].lo); if (SLD[k].inv) f = 1 - f;
        bar(dc, &tr, f, busy ? C_DIM : C_ACC, S(3), S(6));
        sld_text(k, b); text(dc, b, &vl, busy ? C_DIM : C_ACC, fUI, DT_LEFT | DT_END_ELLIPSIS);
    }
    cap_tog(dc, R_AUD, L"Son du PC", cc.audio, 1, busy); cap_tog(dc, R_CUR, L"Curseur souris", cc.cursor, 1, busy || cc.mode == CM_CAMERA);
    cap_tog(dc, R_MKV, L"MKV", !cc.fmt, 0, busy); cap_tog(dc, R_MP4, L"MP4", cc.fmt, 0, busy);
    SetRect(&t, pad, S(378), W - pad, S(398)); text(dc, L"DOSSIER DE SORTIE", &t, C_DIM, fSmall, DT_LEFT);
    cap_chip(dc, R_OUT, cc.outdir, 0, busy, 0); cap_tog(dc, R_BROWSE, L"Parcourir…", 0, 0, busy); cap_tog(dc, R_DESK, L"Bureau", 0, 0, busy);
    SetRect(&t, pad, S(448), W - pad, S(500));
    { wchar_t s[440]; wcscpy(s, capStatus[0] ? capStatus : L"Prêt. Choisissez la source, réglez la qualité puis cliquez sur Enregistrer.");
      if (capRunning && !capStopping) { DWORD e = (GetTickCount() - capT0) / 1000; const wchar_t *nm = wcsrchr(capCurOut, L'\\'); nm = nm ? nm + 1 : capCurOut;
          _snwprintf(s, 439, L"● Enregistrement en cours   %02lu:%02lu:%02lu   ·   %s", e / 3600, (e / 60) % 60, e % 60, nm); s[439] = 0; }
      SetBkMode(dc, TRANSPARENT); SetTextColor(dc, capRunning ? C_RED : (capStatus[0] ? capStatusClr : C_DIM)); SelectObject(dc, fUI);
      DrawTextW(dc, s, -1, &t, DT_LEFT | DT_WORDBREAK | DT_NOPREFIX | DT_END_ELLIPSIS); }
    /* boutons d'action */
    { RECT r = capR[R_REC]; int dis = capStopping; fill(dc, &r, capHover == R_REC && !dis ? C_TROU : C_HOT);
      frect(dc, r.left, r.bottom - 2, r.right, r.bottom, dis ? C_DIM : (capRunning ? C_RED : C_ACC));
      int cx = r.left + S(30), cy = (r.top + r.bottom) / 2;
      if (capRunning) frect(dc, cx - S(6), cy - S(6), cx + S(6), cy + S(6), dis ? C_DIM : C_RED);
      else { SetDCBrushColor(dc, C_RED); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN)); Ellipse(dc, cx - S(7), cy - S(7), cx + S(7), cy + S(7)); }
      RECT x = r; x.left += S(50); text(dc, capStopping ? L"Finalisation…" : (capRunning ? L"Arrêter" : L"Enregistrer"), &x, dis ? C_DIM : C_FG, fUI, DT_LEFT); }
    cap_tog(dc, R_CLOSE, L"Fermer", 0, 0, 0);
    if (capLast[0] && !capRunning) { cap_tog(dc, R_OPEN, L"Ouvrir le dossier", 0, 0, 0); cap_tog(dc, R_PLAY, L"Lire", 0, 0, 0); }
}

static void cap_screen_menu(void) {
    mons_refresh(); HMENU m = CreatePopupMenu();
    AppendMenuW(m, MF_STRING | (capMon == 0 ? MF_CHECKED : 0), 100, L"Tous les écrans (bureau complet)"); AppendMenuW(m, MF_SEPARATOR, 0, NULL);
    for (int i = 0; i < nMons; i++) AppendMenuW(m, MF_STRING | (capMon == i + 1 ? MF_CHECKED : 0), 101 + i, mons[i].name);
    POINT p = { capR[R_TARGET].left, capR[R_TARGET].bottom }; ClientToScreen(hCap, &p);
    int c = TrackPopupMenu(m, TPM_LEFTALIGN | TPM_TOPALIGN | TPM_RETURNCMD, p.x, p.y, 0, hCap, NULL); DestroyMenu(m);
    if (c >= 100) { capMon = c - 100; cap_save(); }
}
static void cap_window_menu(void) {
    nWl = 0; EnumWindows(win_cb, 0); HMENU m = CreatePopupMenu();
    for (int i = 0; i < nWl; i++) { wchar_t e[170]; esc_amp(wl[i].t, e, 170); AppendMenuW(m, MF_STRING | (wl[i].h == capWin ? MF_CHECKED : 0), 200 + i, e); }
    if (!nWl) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune fenêtre disponible");
    POINT p = { capR[R_TARGET].left, capR[R_TARGET].bottom }; ClientToScreen(hCap, &p);
    int c = TrackPopupMenu(m, TPM_LEFTALIGN | TPM_TOPALIGN | TPM_RETURNCMD, p.x, p.y, 0, hCap, NULL); DestroyMenu(m);
    if (c >= 200 && c < 200 + nWl) capWin = wl[c - 200].h;
}
/* ----- camera : peripheriques locaux (DirectShow, via ffmpeg) ou flux IP ----- */
static struct { wchar_t n[120]; } camL[16]; static int nCam;
static int cam_list(void) {
    wchar_t ffp[MAX_PATH], cl[MAX_PATH + 140]; static char out[16000]; nCam = 0; ff_path(ffp);
    _snwprintf(cl, MAX_PATH + 139, L"\"%s\" -hide_banner -list_devices true -f dshow -i dummy", ffp); cl[MAX_PATH + 139] = 0;
    HCURSOR oc = SetCursor(LoadCursor(NULL, IDC_WAIT)); run_capture(cl, out, sizeof out, 9000); SetCursor(oc);
    int inVideo = 0; char *p = out;
    while (*p && nCam < 16) {
        char *e = strchr(p, '\n'); size_t len = e ? (size_t)(e - p) : strlen(p); char line[400]; if (len > 399) len = 399; memcpy(line, p, len); line[len] = 0;
        p = e ? e + 1 : p + strlen(p);
        if (strstr(line, "DirectShow video devices")) { inVideo = 1; continue; }
        if (strstr(line, "DirectShow audio devices")) { inVideo = 0; continue; }
        if (strstr(line, "Alternative name")) continue;
        char *q1 = strchr(line, '"'); if (!q1) continue;
        int isVid = strstr(line, "(video)") != NULL || (inVideo && !strstr(line, "(audio)")); if (!isVid) continue;
        char *q2 = strchr(q1 + 1, '"'); if (!q2) continue; *q2 = 0;
        wchar_t w[120]; u8w(q1 + 1, w, 120); int dup = 0; for (int i = 0; i < nCam; i++) if (!wcscmp(camL[i].n, w)) dup = 1;
        if (!dup && !wcschr(w, L'"')) wcscpy(camL[nCam++].n, w);
    }
    return nCam;
}
static void cap_camera_menu(void) {
    cam_list(); HMENU m = CreatePopupMenu(), sz = CreatePopupMenu();
    if (!nCam) AppendMenuW(m, MF_STRING | MF_GRAYED, 0, L"Aucune caméra détectée");
    for (int i = 0; i < nCam; i++) { wchar_t e[130]; esc_amp(camL[i].n, e, 130); AppendMenuW(m, MF_STRING | (!wcscmp(camDev, camL[i].n) ? MF_CHECKED : 0), 500 + i, e); }
    AppendMenuW(m, MF_SEPARATOR, 0, NULL);
    for (int i = 0; i < 4; i++) AppendMenuW(sz, MF_STRING | (camSize == i ? MF_CHECKED : 0), 480 + i, i ? CAM_SZ[i] : L"Automatique");
    AppendMenuW(m, MF_POPUP, (UINT_PTR)sz, L"Résolution");
    POINT p = { capR[R_TARGET].left, capR[R_TARGET].bottom }; ClientToScreen(hCap, &p);
    int c = TrackPopupMenu(m, TPM_LEFTALIGN | TPM_TOPALIGN | TPM_RETURNCMD, p.x, p.y, 0, hCap, NULL); DestroyMenu(m);
    if (c >= 500 && c < 500 + nCam) { wcscpy(camDev, camL[c - 500].n); cap_save(); cam_preview_start(1); }
    else if (c >= 480 && c <= 483) { camSize = c - 480; cap_save(); cam_preview_start(1); }
}
static void cap_browse(void) {
    BROWSEINFOW bi; memset(&bi, 0, sizeof bi); bi.hwndOwner = hCap; bi.lpszTitle = L"Dossier de sortie des captures"; bi.ulFlags = BIF_RETURNONLYFSDIRS | BIF_NEWDIALOGSTYLE;
    LPITEMIDLIST pl = SHBrowseForFolderW(&bi);
    if (pl) { wchar_t p[MAX_PATH]; if (SHGetPathFromIDListW(pl, p)) { wcscpy(cc.outdir, p); cap_save(); } CoTaskMemFree(pl); }
}

static LRESULT CALLBACK CapProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps); RECT rc; GetClientRect(h, &rc);
        HDC md = CreateCompatibleDC(dc); HBITMAP bm = CreateCompatibleBitmap(dc, rc.right, rc.bottom); HGDIOBJ old = SelectObject(md, bm);
        cap_paint(md, rc.right, rc.bottom); BitBlt(dc, 0, 0, rc.right, rc.bottom, md, 0, 0, SRCCOPY);
        SelectObject(md, old); DeleteObject(bm); DeleteDC(md); EndPaint(h, &ps); return 0; }
    case WM_MOUSEMOVE: {
        int x = GET_X_LPARAM(lp), y = GET_Y_LPARAM(lp);
        if (capDrag >= 0) { sld_set(capDrag, x); InvalidateRect(h, NULL, FALSE); }
        else { int nh = cap_hit(x, y); if (nh != capHover) { capHover = nh; InvalidateRect(h, NULL, FALSE); } TRACKMOUSEEVENT t = { sizeof t, TME_LEAVE, h, 0 }; TrackMouseEvent(&t); }
        return 0; }
    case WM_MOUSELEAVE: capHover = -1; InvalidateRect(h, NULL, FALSE); return 0;
    case WM_LBUTTONDOWN: {
        int id = cap_hit(GET_X_LPARAM(lp), GET_Y_LPARAM(lp)); if (id < 0) return 0;
        int locked = (capRunning || capPaused) && id != R_REC && id != R_CLOSE && id != R_PAUSE;
        if (locked) return 0;
        switch (id) {
        case R_M0: case R_M1: case R_M2: case R_M3: cc.mode = id - R_M0; cap_save(); if (cc.mode == CM_CAMERA) cam_preview_start(1); else cam_preview_stop(); break;
        case R_TARGET: if (cc.mode == CM_SCREEN) cap_screen_menu(); else if (cc.mode == CM_WINDOW) cap_window_menu(); else if (cc.mode == CM_CAMERA) cap_camera_menu(); else cap_pick_zone(); break;
        case R_ZONE: cap_pick_zone(); break;
        case R_S0: case R_S1: case R_S2: case R_S3: capDrag = id - R_S0; SetCapture(h); sld_set(capDrag, GET_X_LPARAM(lp)); break;
        case R_AUD: cc.audio = !cc.audio; cap_save(); break;
        case R_CUR: if (cc.mode != CM_CAMERA) { cc.cursor = !cc.cursor; cap_save(); } break;
        case R_MKV: cc.fmt = 0; cap_save(); break;
        case R_MP4: cc.fmt = 1; cap_save(); break;
        case R_OUT: case R_BROWSE: cap_browse(); break;
        case R_DESK: desktop_dir(cc.outdir); cap_save(); break;
        case R_REC: if (capPaused) cap_finalize(NULL); else if (!capRunning) cap_start(); else cap_stop(); break;
        case R_PAUSE: cap_do_pause(); break;
        case R_OPEN: { wchar_t a[MAX_PATH + 20]; _snwprintf(a, MAX_PATH + 19, L"/select,\"%s\"", capLast); a[MAX_PATH + 19] = 0; ShellExecuteW(NULL, L"open", L"explorer.exe", a, NULL, SW_SHOWNORMAL); } break;
        case R_PLAY: if (mpv) { load_file(capLast); ShowWindow(hMain, SW_RESTORE); SetForegroundWindow(hMain); } break;
        case R_CLOSE: SendMessage(h, WM_CLOSE, 0, 0); return 0;
        }
        InvalidateRect(h, NULL, FALSE); return 0; }
    case WM_LBUTTONUP: if (capDrag >= 0) { capDrag = -1; ReleaseCapture(); cap_save(); InvalidateRect(h, NULL, FALSE); } return 0;
    case WM_TIMER:
        if (wp == 2 && capRunning) {
            if (!capStopping && capProc && WaitForSingleObject(capProc, 0) == WAIT_OBJECT_0) cap_finish(1);   /* FFmpeg s'est arrete tout seul */
            else { InvalidateRect(h, NULL, FALSE); inval(); }
        }
        return 0;
    case WM_CAP_DONE:
        if (capStopThr) { CloseHandle(capStopThr); capStopThr = NULL; }
        cap_finish(0); if (capCloseAfter) { capCloseAfter = 0; if (capPaused) cap_finalize(NULL); DestroyWindow(h); }
        return 0;
    case WM_CLOSE:
        if (capRunning) { capCloseAfter = 1; capPausing = 0; cap_stop(); return 0; }
        if (capPaused) cap_finalize(NULL);
        DestroyWindow(h); return 0;
    case WM_NOTIFY: { NMHDR *n = (NMHDR *)lp; if (n->code == TTN_GETDISPINFOW) { NMTTDISPINFOW *d = (NMTTDISPINFOW *)lp; d->lpszText = (LPWSTR)tip_text((int)n->idFrom); d->hinst = NULL; } return 0; }
    case WM_DESTROY: if (!capQuit) cam_preview_stop(); hTip = NULL; if (hFrame) { DestroyWindow(hFrame); hFrame = NULL; } hCap = NULL; return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

static void capture_window(void) {
    static int reg = 0;
    if (hCap) { if (IsIconic(hCap)) ShowWindow(hCap, SW_RESTORE); SetForegroundWindow(hCap); return; }
    if (!reg) {
        if (!brDlg) { brDlg = CreateSolidBrush(C_BAR); brEdit = CreateSolidBrush(C_BG); }
        WNDCLASSW wc; memset(&wc, 0, sizeof wc); wc.lpfnWndProc = CapProc; wc.hInstance = hInst; wc.lpszClassName = L"LavCap";
        wc.hCursor = LoadCursor(NULL, IDC_ARROW); wc.hIcon = LoadIconW(hInst, MAKEINTRESOURCEW(1)); RegisterClassW(&wc); reg = 1;
    }
    cap_load(); mons_refresh(); capStatus[0] = 0; capLast[0] = 0;
    DWORD st = WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX; RECT r = { 0, 0, S(CAP_W), S(CAP_H) }; AdjustWindowRectEx(&r, st, FALSE, 0);
    RECT mr; GetWindowRect(hMain, &mr); int w = r.right - r.left, hh = r.bottom - r.top;
    hCap = CreateWindowExW(0, L"LavCap", L"Capture écran / caméra", st, mr.left + ((mr.right - mr.left) - w) / 2, mr.top + ((mr.bottom - mr.top) - hh) / 2, w, hh, NULL, NULL, hInst, NULL);
    BOOL dark = TRUE; HMODULE dwm = LoadLibraryW(L"dwmapi.dll");
    if (dwm) { HRESULT (WINAPI *f)(HWND, DWORD, LPCVOID, DWORD) = (void *)GetProcAddress(dwm, "DwmSetWindowAttribute"); if (f) { f(hCap, 20, &dark, sizeof dark); f(hCap, 19, &dark, sizeof dark); } }
    ShowWindow(hCap, SW_SHOW); SetForegroundWindow(hCap);
    if (cc.mode == CM_CAMERA && camDev[0]) cam_preview_start(1);
}

static int install_window(int needMpv, int needFf, int ask);
static void capture_open(void) {
    if (!ff_present()) {
        if (install_window(0, 1, 1) != 1 || !ff_present()) return;
    }
    capture_window();
}


/* ================= fond anime pour les flux audio : vagues qui suivent la musique ================= */
#define VB 48
static float vizBands[VB], vizLvl; static volatile int vizStop, vizFallback; static HANDLE vizThr;
static wchar_t vizTitle[256];

static void viz_analyze(const float *blk, const float *coef, const float *win) {
    float tmp[2048]; double e = 0;
    for (int i = 0; i < 2048; i++) { tmp[i] = blk[i] * win[i]; e += blk[i] * blk[i]; }
    float rms = sqrtf((float)(e / 2048.0)); float lv = rms * 4.0f; if (lv > 1) lv = 1;
    vizLvl += (lv - vizLvl) * (lv > vizLvl ? 0.6f : 0.15f);
    for (int k = 0; k < VB; k++) {
        float s1 = 0, s2 = 0, c = coef[k];
        for (int i = 0; i < 2048; i++) { float s0 = tmp[i] + c * s1 - s2; s2 = s1; s1 = s0; }
        float pw = s1 * s1 + s2 * s2 - c * s1 * s2; if (pw < 0) pw = 0;
        float amp = sqrtf(pw) * 4.0f / 2048.0f;
        float v = (20.0f * log10f(amp + 1e-6f) + 62.0f) / 50.0f; if (v < 0) v = 0; if (v > 1) v = 1;
        vizBands[k] += (v - vizBands[k]) * (v > vizBands[k] ? 0.55f : 0.12f);
    }
}

static DWORD WINAPI viz_thread(LPVOID a) {
    (void)a;
    IMMDeviceEnumerator *en = NULL; IMMDevice *dev = NULL; IAudioClient *ac = NULL; IAudioCaptureClient *cl = NULL; WAVEFORMATEX *wf = NULL;
    int started = 0, isF = 0, ch = 2, rate = 48000; HRESULT hr;
    static float win[2048]; float coef[VB], blk[2048]; int nb = 0;
    CoInitializeEx(NULL, COINIT_MULTITHREADED);
    hr = CoCreateInstance(&G_CLSID_MMDevEnum, NULL, CLSCTX_ALL, &G_IID_IMMDevEnum, (void **)&en);
    if (SUCCEEDED(hr)) hr = IMMDeviceEnumerator_GetDefaultAudioEndpoint(en, eRender, eConsole, &dev);
    if (SUCCEEDED(hr)) hr = IMMDevice_Activate(dev, &G_IID_IAudioClient, CLSCTX_ALL, NULL, (void **)&ac);
    if (SUCCEEDED(hr)) hr = IAudioClient_GetMixFormat(ac, &wf);
    if (SUCCEEDED(hr)) {
        int isP = wf->wFormatTag == WAVE_FORMAT_PCM; isF = wf->wFormatTag == WAVE_FORMAT_IEEE_FLOAT;
        if (wf->wFormatTag == WAVE_FORMAT_EXTENSIBLE) { WAVEFORMATEXTENSIBLE *we = (WAVEFORMATEXTENSIBLE *)wf; isF = IsEqualGUID(&we->SubFormat, &G_SUB_FLOAT); isP = IsEqualGUID(&we->SubFormat, &G_SUB_PCM); }
        ch = wf->nChannels; rate = (int)wf->nSamplesPerSec;
        if (ch < 1 || !((isF && wf->wBitsPerSample == 32) || (isP && wf->wBitsPerSample == 16))) hr = E_FAIL;
        else hr = IAudioClient_Initialize(ac, AUDCLNT_SHAREMODE_SHARED, AUDCLNT_STREAMFLAGS_LOOPBACK, 10000000, 0, wf, NULL);
    }
    if (SUCCEEDED(hr)) hr = IAudioClient_GetService(ac, &G_IID_IACapture, (void **)&cl);
    if (FAILED(hr)) { vizFallback = 1; goto out; }
    vizFallback = 0;
    for (int i = 0; i < 2048; i++) win[i] = 0.5f - 0.5f * cosf(2.0f * 3.14159265f * i / 2047.0f);
    for (int k = 0; k < VB; k++) { float f = 40.0f * powf(12000.0f / 40.0f, (float)k / (VB - 1)); if (f > rate * 0.45f) f = rate * 0.45f; coef[k] = 2.0f * cosf(2.0f * 3.14159265f * f / rate); }
    IAudioClient_Start(ac); started = 1;
    while (!vizStop) {
        UINT32 np = 0; int got = 0;
        while (!vizStop && SUCCEEDED(IAudioCaptureClient_GetNextPacketSize(cl, &np)) && np) {
            BYTE *d = NULL; UINT32 n = 0; DWORD fl = 0;
            if (FAILED(IAudioCaptureClient_GetBuffer(cl, &d, &n, &fl, NULL, NULL))) break;
            UINT32 nf = n; got = 1;
            for (UINT32 i = 0; i < n; i++) {
                float s = 0;
                if (!(fl & AUDCLNT_BUFFERFLAGS_SILENT)) { for (int c = 0; c < ch; c++) s += isF ? ((float *)d)[i * ch + c] : ((short *)d)[i * ch + c] / 32768.0f; s /= ch; }
                blk[nb++] = s;
                if (nb == 2048) { viz_analyze(blk, coef, win); memmove(blk, blk + 1024, 1024 * sizeof(float)); nb = 1024; }
            }
            IAudioCaptureClient_ReleaseBuffer(cl, nf);
        }
        if (!got) { for (int k = 0; k < VB; k++) vizBands[k] *= 0.9f; vizLvl *= 0.9f; }
        Sleep(10);
    }
out:
    if (started) IAudioClient_Stop(ac);
    if (cl) IAudioCaptureClient_Release(cl);
    if (ac) IAudioClient_Release(ac);
    if (dev) IMMDevice_Release(dev);
    if (en) IMMDeviceEnumerator_Release(en);
    if (wf) CoTaskMemFree(wf);
    CoUninitialize();
    return 0;
}

static void viz_apply(void) {
    if (vizOn) {
        if (vizThr && WaitForSingleObject(vizThr, 0) == WAIT_OBJECT_0) { CloseHandle(vizThr); vizThr = NULL; }
        if (!vizThr) { vizStop = 0; vizThr = CreateThread(NULL, 0, viz_thread, NULL, 0, NULL); }
        vizTitle[0] = 0;
        if (chanTitle[0]) wcsncpy(vizTitle, chanTitle, 255);
        else { char *t = p_get_property_string(mpv, "media-title"); if (t) { u8w(t, vizTitle, 256); p_free(t); } }
        SetTimer(hViz, 3, 33, NULL);
    } else {
        KillTimer(hViz, 3); vizStop = 1;
        if (vizThr) { WaitForSingleObject(vizThr, 1500); CloseHandle(vizThr); vizThr = NULL; }
    }
    do_layout();
}
static void viz_update(int realVideo) {
    int on = playing && nAud > 0 && !realVideo;
    if (on != vizOn) { vizOn = on; viz_apply(); }
}

static COLORREF mixc(COLORREF a, COLORREF b, double f) {
    if (f < 0) f = 0; if (f > 1) f = 1;
    return RGB((int)(GetRValue(a) + (GetRValue(b) - GetRValue(a)) * f), (int)(GetGValue(a) + (GetGValue(b) - GetGValue(a)) * f), (int)(GetBValue(a) + (GetBValue(b) - GetBValue(a)) * f));
}
static COLORREF viz_bg(int y, int h) { double k = (double)y / (h ? h : 1); return RGB((int)(3 + 5 * k), (int)(9 + 27 * k), (int)(22 + 54 * k)); }
typedef struct { float x, y, r, vy, vx, ph, a; int on, fillc; } Bub;
static Bub bub[56]; static DWORD bubT; static unsigned rngs = 2463534242u; static float prevBass;
static float rndf(void) { rngs ^= rngs << 13; rngs ^= rngs >> 17; rngs ^= rngs << 5; return (rngs & 0xFFFFFF) / 16777216.0f; }
static double rib_cy(int h, double u, double t, double m, double bass) {
    double sm = u * u * (3 - 2 * u);                                   /* S-curve : monte de gauche a droite */
    return h * (0.74 - 0.24 * sm) + sin(u * 7.0 + t * 1.1) * h * 0.012 * (1 + 3 * bass) - m * h * 0.075;
}

static void draw_viz_gdi(HDC dc, int w, int h) {
    double t = GetTickCount() / 1000.0; const COLORREF ACC = RGB(23, 147, 209), LIGHT = RGB(125, 207, 255);
    float bands[VB], lv = vizLvl, bass = 0, mid = 0, hi = 0;
    for (int k = 0; k < VB; k++) bands[k] = vizFallback ? (float)(0.25 + 0.2 * sin(t * 2.0 + k * 0.4)) : vizBands[k];
    if (vizFallback) lv = (float)(0.35 + 0.15 * sin(t * 1.3));
    for (int k = 0; k < 8; k++) bass += bands[k] / 8; for (int k = 8; k < 26; k++) mid += bands[k] / 18; for (int k = 26; k < VB; k++) hi += bands[k] / (VB - 26);
    /* fond : degrade sombre + fines lignes (aspect brosse) */
    for (int y = 0; y < h; y += 2) { COLORREF c = viz_bg(y, h); if ((y / 2) & 1) c = RGB(GetRValue(c) + 2, GetGValue(c) + 2, GetBValue(c) + 2); frect(dc, 0, y, w, y + 2, c); }
    int step = (w + 179) / 180; if (step < 4) step = 4;
    static POINT pa[420], pb[420];
    /* grandes courbes douces en arriere-plan */
    for (int j = 0; j < 2; j++) {
        int n = 0;
        for (int x = 0; x <= w + step; x += step) {
            double u = (double)(x > w ? w : x) / (w ? w : 1);
            double y = h * (0.52 - 0.30 * u * u * (3 - 2 * u) - 0.10 * j) + sin(u * 3.0 + t * 0.15 + j) * h * 0.02;
            pa[n].x = x; pa[n].y = (LONG)y; if (++n >= 414) break;
        }
        pa[n].x = w; pa[n].y = 0; pa[n + 1].x = 0; pa[n + 1].y = 0;
        poly(dc, pa, n + 2, j ? RGB(10, 30, 62) : RGB(8, 24, 52));
    }
    /* bulles : mise a jour */
    { DWORD now = GetTickCount(); float dt = bubT ? (now - bubT) / 1000.0f : 0.03f; bubT = now; if (dt > 0.1f) dt = 0.1f;
      int spawn = 0; if (bass - prevBass > 0.08f && bass > 0.3f) spawn += 3 + (int)(bass * 4); prevBass = bass;
      if (rndf() < (0.10f + 0.9f * lv) * dt * 30.0f) spawn++;
      for (int s = 0; s < spawn; s++) for (int i = 0; i < 56; i++) if (!bub[i].on) {
          Bub *b = &bub[i]; double u = rndf(); b->x = (float)(u * w);
          b->y = (float)(rib_cy(h, u, t, 0, bass) + (rndf() - 0.5f) * S(30)); b->r = S(3) + rndf() * S(13) * (0.6f + bass);
          b->vy = -(S(16) + rndf() * S(46)) * (0.7f + lv); b->vx = (rndf() - 0.5f) * S(18); b->ph = rndf() * 6.28f; b->a = 1; b->on = 1; b->fillc = (rndf() < 0.3f && b->r < S(8)); break; }
      for (int i = 0; i < 56; i++) if (bub[i].on) {
          Bub *b = &bub[i]; b->y += b->vy * dt; b->x += b->vx * dt + (float)sin(b->ph + t) * S(6) * dt; b->a -= dt * 0.16f;
          if (b->a <= 0 || b->y < -b->r) b->on = 0; } }
    /* ruban lumineux (halo + lignes fines) */
    { int n = 0; double cy[420], tp[420]; int xs[420];
      for (int x = 0; x <= w + step; x += step) {
          double u = (double)(x > w ? w : x) / (w ? w : 1); double bi = u * (VB - 1); int b0 = (int)bi, b1 = b0 + 1 < VB ? b0 + 1 : b0; double fr = bi - b0;
          double m = bands[b0] * (1 - fr) + bands[b1] * fr;
          cy[n] = rib_cy(h, u, t, m, bass); tp[n] = pow(sin(3.14159265 * u), 0.7) * (1 + 0.6 * lv); xs[n] = x; if (++n >= 414) break; }
      for (int g = 5; g >= 0; g--) {
          double wd = S(10) + S(10) * g * (1 + lv); int k = 0;
          for (int i = 0; i < n; i++) { pa[k].x = xs[i]; pa[k].y = (LONG)(cy[i] - wd * tp[i] * 0.5); k++; }
          for (int i = n - 1; i >= 0; i--) { pa[k].x = xs[i]; pa[k].y = (LONG)(cy[i] + wd * tp[i] * 0.5); k++; }
          poly(dc, pa, k, mixc(viz_bg((int)(h * 0.7), h), ACC, 0.05 + 0.075 * (5 - g) + 0.15 * lv * (g < 2)));
      }
      for (int l = 0; l < 7; l++) {
          double o = (l - 3) * S(4.5) * (1 + 0.8 * lv), ph = l * 0.9; int k = 0;
          for (int i = 0; i < n; i++) { pb[k].x = xs[i]; pb[k].y = (LONG)(cy[i] + o * tp[i] + sin(xs[i] * 0.011 + t * (0.7 + 0.15 * l) + ph) * S(2) * (1 + 3 * mid) * tp[i]); k++; }
          HPEN pn = CreatePen(PS_SOLID, l == 3 ? S(2) : S(1), l == 3 ? RGB(228, 246, 255) : mixc(viz_bg((int)(h * 0.7), h), LIGHT, 0.30 + 0.07 * (3 - abs(l - 3)) + 0.2 * hi)), op = SelectObject(dc, pn);
          Polyline(dc, pb, k); SelectObject(dc, op); DeleteObject(pn);
      } }
    /* bulles : dessin (anneaux lumineux + petits points pleins) */
    { SelectObject(dc, GetStockObject(NULL_BRUSH));
      for (int i = 0; i < 56; i++) if (bub[i].on) {
          Bub *b = &bub[i]; double a = b->a * (0.40 + 0.60 * (lv * 1.6 > 1 ? 1 : lv * 1.6 + 0.15)); COLORREF bg = viz_bg((int)b->y, h);
          double r = b->r * (1 + 0.25 * bass * sin(t * 6 + b->ph)); int ir = (int)r; if (ir < 2) ir = 2;
          if (b->fillc) { SetDCBrushColor(dc, mixc(bg, ACC, a)); SelectObject(dc, GetStockObject(DC_BRUSH)); SelectObject(dc, GetStockObject(NULL_PEN)); Ellipse(dc, (int)b->x - ir / 2, (int)b->y - ir / 2, (int)b->x + ir / 2, (int)b->y + ir / 2); SelectObject(dc, GetStockObject(NULL_BRUSH)); continue; }
          HPEN g1 = CreatePen(PS_SOLID, S(4), mixc(bg, ACC, a * 0.22)), g2 = CreatePen(PS_SOLID, ir > S(8) ? S(2) : S(1), mixc(bg, LIGHT, a * 0.85)), op;
          op = SelectObject(dc, g1); Ellipse(dc, (int)b->x - ir, (int)b->y - ir, (int)b->x + ir, (int)b->y + ir);
          SelectObject(dc, g2); Ellipse(dc, (int)b->x - ir, (int)b->y - ir, (int)b->x + ir, (int)b->y + ir);
          SelectObject(dc, op); DeleteObject(g1); DeleteObject(g2); } }
    /* titre */
    { static HFONT fBig; static int fd; if (!fBig || fd != dpi) { if (fBig) DeleteObject(fBig); fBig = CreateFontW(-S(36), 0, 0, 0, FW_LIGHT, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI"); fd = dpi; }
      RECT tr = { S(20), (int)(h * 0.12), w - S(20), (int)(h * 0.12) + S(56) };
      if (vizTitle[0]) text(dc, vizTitle, &tr, RGB(220, 228, 234), fBig, DT_CENTER | DT_END_ELLIPSIS);
      RECT sr = { S(20), tr.bottom, w - S(20), tr.bottom + S(24) }; text(dc, L"♪  Lecture audio", &sr, C_DIM, fUI, DT_CENTER); }
}

/* ---------- GDI+ (chargé dynamiquement) : rendu anti-crénelé du fond animé ---------- */
typedef struct { float X, Y; } GpPtF;
typedef struct { float X, Y, W, H; } GpRcF;
typedef struct { UINT32 ver; void *cb; BOOL noThr, noCodec; } GpStartIn;
#define GPA(a, r, g, b) ((DWORD)((((DWORD)(a)) << 24) | (((DWORD)(r)) << 16) | (((DWORD)(g)) << 8) | ((DWORD)(b))))
static HMODULE gpMod; static int gpOk, gpTried; static ULONG_PTR gpTok;
static int (WINAPI *pGpStart)(ULONG_PTR *, const GpStartIn *, void *);
static int (WINAPI *pGpFromHDC)(HDC, void **);
static int (WINAPI *pGpDelG)(void *);
static int (WINAPI *pGpSmooth)(void *, int);
static int (WINAPI *pGpPixOff)(void *, int);
static int (WINAPI *pGpPen)(DWORD, float, int, void **);
static int (WINAPI *pGpDelPen)(void *);
static int (WINAPI *pGpPenJoin)(void *, int);
static int (WINAPI *pGpPenCaps)(void *, int);
static int (WINAPI *pGpPenCape)(void *, int);
static int (WINAPI *pGpSolid)(DWORD, void **);
static int (WINAPI *pGpDelBr)(void *);
static int (WINAPI *pGpLines)(void *, void *, const GpPtF *, int);
static int (WINAPI *pGpCurve)(void *, void *, const GpPtF *, int);
static int (WINAPI *pGpFillPoly)(void *, void *, const GpPtF *, int, int);
static int (WINAPI *pGpFillEll)(void *, void *, float, float, float, float);
static int (WINAPI *pGpDrawEll)(void *, void *, float, float, float, float);
static int (WINAPI *pGpFillRect)(void *, void *, float, float, float, float);
static int (WINAPI *pGpLinBr)(const GpRcF *, DWORD, DWORD, int, int, void **);
static int (WINAPI *pGpPath)(int, void **);
static int (WINAPI *pGpPathEll)(void *, float, float, float, float);
static int (WINAPI *pGpDelPath)(void *);
static int (WINAPI *pGpPGrad)(void *, void **);
static int (WINAPI *pGpPGCenter)(void *, DWORD);
static int (WINAPI *pGpPGSurr)(void *, const DWORD *, int *);
static int (WINAPI *pGpFillPath)(void *, void *, void *);
static int gp_init(void) {
    if (gpTried) return gpOk; gpTried = 1;
    gpMod = LoadLibraryW(L"gdiplus.dll"); if (!gpMod) return 0;
#define LD(v, n) *(FARPROC *)&v = GetProcAddress(gpMod, n); if (!v) return 0;
    LD(pGpStart, "GdiplusStartup") LD(pGpFromHDC, "GdipCreateFromHDC") LD(pGpDelG, "GdipDeleteGraphics") LD(pGpSmooth, "GdipSetSmoothingMode")
    LD(pGpPixOff, "GdipSetPixelOffsetMode") LD(pGpPen, "GdipCreatePen1") LD(pGpDelPen, "GdipDeletePen") LD(pGpPenJoin, "GdipSetPenLineJoin")
    LD(pGpPenCaps, "GdipSetPenStartCap") LD(pGpPenCape, "GdipSetPenEndCap") LD(pGpSolid, "GdipCreateSolidFill") LD(pGpDelBr, "GdipDeleteBrush")
    LD(pGpLines, "GdipDrawLines") LD(pGpCurve, "GdipDrawCurve") LD(pGpFillPoly, "GdipFillPolygon") LD(pGpFillEll, "GdipFillEllipse")
    LD(pGpDrawEll, "GdipDrawEllipse") LD(pGpFillRect, "GdipFillRectangle") LD(pGpLinBr, "GdipCreateLineBrushFromRect")
    LD(pGpPath, "GdipCreatePath") LD(pGpPathEll, "GdipAddPathEllipse") LD(pGpDelPath, "GdipDeletePath") LD(pGpPGrad, "GdipCreatePathGradientFromPath")
    LD(pGpPGCenter, "GdipSetPathGradientCenterColor") LD(pGpPGSurr, "GdipSetPathGradientSurroundColorsWithCount") LD(pGpFillPath, "GdipFillPath")
#undef LD
    GpStartIn si = { 1, NULL, FALSE, FALSE }; if (pGpStart(&gpTok, &si, NULL) != 0) return 0;
    gpOk = 1; return 1;
}
/* palette bleue (façon fond d'écran Arch) */
#define VB_ACC   RGB(23, 147, 209)
#define VB_LIGHT RGB(125, 207, 255)
#define VB_CORE  RGB(228, 246, 255)
static void gp_pen_line(void *g, DWORD col, float wd, const GpPtF *p, int n) {
    void *pn = NULL; if (pGpPen(col, wd, 2, &pn)) return; pGpPenJoin(pn, 2); pGpPenCaps(pn, 2); pGpPenCape(pn, 2); pGpLines(g, pn, p, n); pGpDelPen(pn);
}
static void gp_fill_ell(void *g, DWORD col, float cx, float cy, float rx, float ry) {
    void *b = NULL; if (pGpSolid(col, &b)) return; pGpFillEll(g, b, cx - rx, cy - ry, rx * 2, ry * 2); pGpDelBr(b);
}
static void gp_ring(void *g, DWORD col, float wd, float cx, float cy, float r) {
    void *pn = NULL; if (pGpPen(col, wd, 2, &pn)) return; pGpDrawEll(g, pn, cx - r, cy - r, r * 2, r * 2); pGpDelPen(pn);
}
/* halo doux : dégradé radial centre -> transparent */
static void gp_glow(void *g, COLORREF c, int alpha, float cx, float cy, float rx, float ry) {
    void *path = NULL, *pg = NULL; if (pGpPath(0, &path)) return;
    pGpPathEll(path, cx - rx, cy - ry, rx * 2, ry * 2);
    if (!pGpPGrad(path, &pg)) { DWORD sur = GPA(0, GetRValue(c), GetGValue(c), GetBValue(c)); int cnt = 1;
        pGpPGCenter(pg, GPA(alpha, GetRValue(c), GetGValue(c), GetBValue(c))); pGpPGSurr(pg, &sur, &cnt); pGpFillPath(g, pg, path); pGpDelBr(pg); }
    pGpDelPath(path);
}
static void viz_title(HDC dc, int w, int h) {
    static HFONT fBig; static int fd; if (!fBig || fd != dpi) { if (fBig) DeleteObject(fBig); fBig = CreateFontW(-S(36), 0, 0, 0, FW_LIGHT, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI"); fd = dpi; }
    RECT tr = { S(20), (int)(h * 0.12), w - S(20), (int)(h * 0.12) + S(56) };
    if (vizTitle[0]) text(dc, vizTitle, &tr, RGB(226, 238, 248), fBig, DT_CENTER | DT_END_ELLIPSIS);
    RECT sr = { S(20), tr.bottom, w - S(20), tr.bottom + S(24) }; text(dc, L"♪  Lecture audio", &sr, RGB(110, 150, 190), fUI, DT_CENTER);
}
/* rendu GDI+ : anti-crénelage, dégradés, halos — palette bleue */
static int draw_viz_gp(HDC dc, int w, int h) {
    double t = GetTickCount() / 1000.0;
    float bands[VB], lv = vizLvl, bass = 0, mid = 0, hi = 0;
    for (int k = 0; k < VB; k++) bands[k] = vizFallback ? (float)(0.25 + 0.2 * sin(t * 2.0 + k * 0.4)) : vizBands[k];
    if (vizFallback) lv = (float)(0.35 + 0.15 * sin(t * 1.3));
    for (int k = 0; k < 8; k++) bass += bands[k] / 8; for (int k = 8; k < 26; k++) mid += bands[k] / 18; for (int k = 26; k < VB; k++) hi += bands[k] / (VB - 26);
    void *g = NULL; if (pGpFromHDC(dc, &g) || !g) return 0;
    pGpSmooth(g, 4); pGpPixOff(g, 2);
    /* fond : dégradé marine profond -> bleu nuit */
    { GpRcF rc = { 0, 0, (float)w, (float)h }; void *lb = NULL;
      if (!pGpLinBr(&rc, GPA(255, 3, 9, 22), GPA(255, 8, 36, 76), 1, 0, &lb)) { pGpFillRect(g, lb, 0, 0, (float)w, (float)h); pGpDelBr(lb); } }
    gp_glow(g, VB_ACC, (int)(55 + 70 * lv), w * 0.55f, h * 0.66f, w * 0.75f, h * 0.60f);
    gp_glow(g, RGB(40, 110, 220), 38, w * 0.88f, h * 0.18f, w * 0.40f, h * 0.45f);
    int step = (w + 259) / 260; if (step < 3) step = 3;
    static GpPtF pa[900], pb[450]; static double cyv[450], tpv[450]; static int xs[450];
    /* grandes vagues douces d'arrière-plan */
    for (int j = 0; j < 2; j++) {
        int n = 0;
        for (int x = 0; x <= w + step; x += step) {
            double u = (double)(x > w ? w : x) / (w ? w : 1);
            double y = h * (0.50 - 0.30 * u * u * (3 - 2 * u) - 0.10 * j) + sin(u * 3.0 + t * 0.15 + j) * h * 0.02;
            pa[n].X = (float)x; pa[n].Y = (float)y; if (++n >= 440) break;
        }
        pa[n].X = (float)w; pa[n].Y = 0; pa[n + 1].X = 0; pa[n + 1].Y = 0;
        void *b = NULL; if (!pGpSolid(j ? GPA(46, 16, 70, 140) : GPA(38, 10, 50, 110), &b)) { pGpFillPoly(g, b, pa, n + 2, 0); pGpDelBr(b); }
    }
    /* lignes de contour fines (style fond d'écran Linux) */
    for (int j = -7; j <= 7; j++) {
        int n = 0;
        for (int x = 0; x <= w + step; x += step) {
            double u = (double)(x > w ? w : x) / (w ? w : 1);
            pa[n].X = (float)x; pa[n].Y = (float)(rib_cy(h, u, t * 0.3, 0, 0) + j * h * 0.050 + sin(u * 4.0 + j * 0.6 + t * 0.25) * h * 0.012); if (++n >= 440) break;
        }
        int al = 10 + (7 - abs(j)) * 2 + (int)(10 * lv); gp_pen_line(g, GPA(al, 90, 170, 240), (float)(S(1) > 1 ? S(1) * 0.8 : 1.0), pa, n);
    }
    /* étoiles / particules fixes qui scintillent */
    for (int i = 0; i < 44; i++) {
        double fx = fmod(i * 0.6180339887 + 0.13, 1.0), fy = fmod(i * 0.7548776662 + 0.31, 1.0);
        int al = (int)(60 + 60 * sin(t * (0.8 + (i % 5) * 0.3) + i)); if (al < 8) al = 8;
        gp_fill_ell(g, GPA(al, 170, 220, 255), (float)(fx * w), (float)(fy * h * 0.66), (float)(S(1) * (1 + (i % 3) * 0.5)), (float)(S(1) * (1 + (i % 3) * 0.5)));
    }
    /* bulles : mise à jour */
    { DWORD now = GetTickCount(); float dt = bubT ? (now - bubT) / 1000.0f : 0.03f; bubT = now; if (dt > 0.1f) dt = 0.1f;
      int spawn = 0; if (bass - prevBass > 0.08f && bass > 0.3f) spawn += 3 + (int)(bass * 4); prevBass = bass;
      if (rndf() < (0.10f + 0.9f * lv) * dt * 30.0f) spawn++;
      for (int s = 0; s < spawn; s++) for (int i = 0; i < 56; i++) if (!bub[i].on) {
          Bub *b = &bub[i]; double u = rndf(); b->x = (float)(u * w);
          b->y = (float)(rib_cy(h, u, t, 0, bass) + (rndf() - 0.5f) * S(30)); b->r = S(3) + rndf() * S(13) * (0.6f + bass);
          b->vy = -(S(16) + rndf() * S(46)) * (0.7f + lv); b->vx = (rndf() - 0.5f) * S(18); b->ph = rndf() * 6.28f; b->a = 1; b->on = 1; b->fillc = (rndf() < 0.3f && b->r < S(8)); break; }
      for (int i = 0; i < 56; i++) if (bub[i].on) {
          Bub *b = &bub[i]; b->y += b->vy * dt; b->x += b->vx * dt + (float)sin(b->ph + t) * S(6) * dt; b->a -= dt * 0.16f;
          if (b->a <= 0 || b->y < -b->r) b->on = 0; } }
    /* ruban lumineux */
    { int n = 0;
      for (int x = 0; x <= w + step; x += step) {
          double u = (double)(x > w ? w : x) / (w ? w : 1); double bi = u * (VB - 1); int b0 = (int)bi, b1 = b0 + 1 < VB ? b0 + 1 : b0; double fr = bi - b0;
          double m = bands[b0] * (1 - fr) + bands[b1] * fr;
          cyv[n] = rib_cy(h, u, t, m, bass); tpv[n] = pow(sin(3.14159265 * u), 0.7) * (1 + 0.6 * lv); xs[n] = x; if (++n >= 440) break; }
      for (int gI = 5; gI >= 0; gI--) {
          double wd = S(10) + S(10) * gI * (1 + lv); int k = 0;
          for (int i = 0; i < n; i++) { pa[k].X = (float)xs[i]; pa[k].Y = (float)(cyv[i] - wd * tpv[i] * 0.5); k++; }
          for (int i = n - 1; i >= 0; i--) { pa[k].X = (float)xs[i]; pa[k].Y = (float)(cyv[i] + wd * tpv[i] * 0.5); k++; }
          int al = (int)(10 + 6 * (5 - gI) + (gI < 2 ? 22 * lv : 0)); void *b = NULL;
          if (!pGpSolid(GPA(al, GetRValue(VB_ACC), GetGValue(VB_ACC), GetBValue(VB_ACC)), &b)) { pGpFillPoly(g, b, pa, k, 0); pGpDelBr(b); }
      }
      /* lueur autour de la ligne centrale */
      { int k = 0; for (int i = 0; i < n; i++) { pb[k].X = (float)xs[i]; pb[k].Y = (float)(cyv[i] + sin(xs[i] * 0.011 + t * 1.0) * S(2) * (1 + 3 * mid) * tpv[i]); k++; }
        gp_pen_line(g, GPA(26, 40, 160, 230), (float)S(14), pb, k); gp_pen_line(g, GPA(46, 60, 175, 240), (float)S(7), pb, k); }
      for (int l = 0; l < 9; l++) {
          double o = (l - 4) * S(3.4) * (1 + 0.8 * lv), ph = l * 0.8; int k = 0, cen = (l == 4);
          for (int i = 0; i < n; i++) { pb[k].X = (float)xs[i]; pb[k].Y = (float)(cyv[i] + o * tpv[i] + sin(xs[i] * 0.011 + t * (0.7 + 0.13 * l) + ph) * S(2) * (1 + 3 * mid) * tpv[i]); k++; }
          int al = cen ? 255 : (int)(70 + 22 * (4 - abs(l - 4)) + 60 * hi); if (al > 235) al = 235;
          COLORREF c = cen ? VB_CORE : VB_LIGHT; gp_pen_line(g, GPA(al, GetRValue(c), GetGValue(c), GetBValue(c)), cen ? (float)(S(2) + 0.4) : (float)(S(1) > 1 ? S(1) : 1.1), pb, k);
      } }
    /* cercle orange central : presque rond, tourne, pulse legerement avec la musique */
    { const int NP = 200; static GpPtF cp[210]; float cx = w * 0.5f, cy = h * 0.50f, R0 = (float)((w < h ? w : h) * 0.17);
      static double rot; static DWORD rt; DWORD nowr = GetTickCount(); double dtr = rt ? (nowr - rt) / 1000.0 : 0.03; rt = nowr; if (dtr > 0.1) dtr = 0.1;
      rot += dtr * (0.45 + 1.6 * lv + 1.2 * bass);                             /* vitesse liee au volume */
      R0 *= (float)(1.0 + 0.06 * bass + 0.03 * lv);
      /* anneau principal : legere ondulation qui voyage autour du cercle */
      for (int i = 0; i < NP; i++) { double th = 6.283185307 * i / NP;
          float r = (float)(R0 * (1.0 + 0.012 * sin(th * 5 - rot * 2.0) + (0.014 + 0.05 * mid) * sin(th * 3 + rot * 1.3)));
          cp[i].X = cx + (float)cos(th) * r; cp[i].Y = cy + (float)sin(th) * r; }
      cp[NP] = cp[0];
      { void *b = NULL; if (!pGpSolid(GPA((int)(30 + 36 * lv), 255, 120, 20), &b)) { pGpFillPoly(g, b, cp, NP, 0); pGpDelBr(b); } }
      gp_pen_line(g, GPA(40, 255, 110, 20), (float)S(16), cp, NP + 1); gp_pen_line(g, GPA(72, 255, 140, 30), (float)S(7), cp, NP + 1);
      gp_pen_line(g, GPA(255, 255, 190, 90), (float)S(2.6), cp, NP + 1);
      /* anneau interieur fin */
      for (int i = 0; i < NP; i++) { double th = 6.283185307 * i / NP; float r = R0 * 0.86f; cp[i].X = cx + (float)cos(th) * r; cp[i].Y = cy + (float)sin(th) * r; }
      cp[NP] = cp[0]; gp_pen_line(g, GPA(110, 255, 150, 50), (float)S(1.1), cp, NP + 1);
      /* 3 arcs lumineux qui tournent */
      for (int a = 0; a < 3; a++) { int k = 0; double a0 = rot * 1.15 + a * 2.0943951;
          for (int i = 0; i <= 40; i++) { double th = a0 + (0.95 * i / 40.0); float r = R0 * 1.10f; cp[k].X = cx + (float)cos(th) * r; cp[k].Y = cy + (float)sin(th) * r; k++; }
          gp_pen_line(g, GPA(60, 255, 120, 20), (float)S(9), cp, k); gp_pen_line(g, GPA(230, 255, 215, 140), (float)S(2.4), cp, k); }
      /* graduations exterieures qui tournent en sens inverse, longueur selon le spectre */
      for (int i = 0; i < 60; i++) { double th = -rot * 0.55 + 6.283185307 * i / 60; int bi = (i < 30 ? i : 59 - i) * (VB - 1) / 29; double m = bands[bi];
          float r1 = R0 * 1.22f, r2 = r1 + (float)(S(4) + S(16) * m); GpPtF tk[2] = { { cx + (float)cos(th) * r1, cy + (float)sin(th) * r1 }, { cx + (float)cos(th) * r2, cy + (float)sin(th) * r2 } };
          gp_pen_line(g, GPA((int)(80 + 150 * m), 255, 160, 50), (float)(S(1.6) > 1.4 ? S(1.6) : 1.4), tk, 2); }
      gp_glow(g, RGB(255, 130, 25), (int)(40 + 70 * bass), cx, cy, R0 * 1.9f, R0 * 1.9f);
      gp_fill_ell(g, GPA((int)(90 + 120 * bass), 255, 225, 160), cx, cy, (float)(R0 * (0.08 + 0.10 * bass)), (float)(R0 * (0.08 + 0.10 * bass))); }
    /* bulles : halo radial + anneau net + reflet */
    for (int i = 0; i < 56; i++) if (bub[i].on) {
        Bub *b = &bub[i]; double a = b->a * (0.40 + 0.60 * (lv * 1.6 > 1 ? 1 : lv * 1.6 + 0.15));
        double r = b->r * (1 + 0.25 * bass * sin(t * 6 + b->ph)); if (r < 2) r = 2;
        gp_glow(g, VB_ACC, (int)(a * 110), b->x, b->y, (float)(r * 2.8), (float)(r * 2.8));
        if (b->fillc) { gp_fill_ell(g, GPA((int)(a * 230), 90, 190, 255), b->x, b->y, (float)(r * 0.55), (float)(r * 0.55)); continue; }
        gp_ring(g, GPA((int)(a * 70), 40, 150, 230), (float)S(4), b->x, b->y, (float)r);
        gp_ring(g, GPA((int)(a * 235), 150, 220, 255), (float)(r > S(8) ? S(1.6) : S(1.1)), b->x, b->y, (float)r);
        gp_fill_ell(g, GPA((int)(a * 190), 235, 248, 255), (float)(b->x - r * 0.38), (float)(b->y - r * 0.38), (float)(r * 0.16 + 0.6), (float)(r * 0.16 + 0.6));
    }
    pGpDelG(g);
    viz_title(dc, w, h);
    return 1;
}
static void draw_viz(HDC dc, int w, int h) { if (gp_init() && draw_viz_gp(dc, w, h)) return; draw_viz_gdi(dc, w, h); }

/* ---------- fond par defaut (aucun media) : logo "P-Lite" en degrade ---------- */
static BOOL (WINAPI *pAlphaBlend)(HDC, int, int, int, int, HDC, int, int, int, int, BLENDFUNCTION);
static void draw_splash(HDC dc, int w, int h) {
    if (w < 8 || h < 8) return;
    for (int y = 0; y < h; y++) { double k = (double)y / h; frect(dc, 0, y, w, y + 1, RGB(3 + (int)(5 * k), 8 + (int)(22 * k), 20 + (int)(46 * k))); }
    if (gp_init()) {
        void *g = NULL;
        if (!pGpFromHDC(dc, &g) && g) {
            pGpSmooth(g, 4);
            gp_glow(g, VB_ACC, 72, w * 0.5f, h * 0.47f, w * 0.46f, h * 0.36f);
            gp_glow(g, RGB(40, 110, 220), 34, w * 0.84f, h * 0.18f, w * 0.34f, h * 0.40f);
            static GpPtF pa[320]; int step = (w + 239) / 240; if (step < 4) step = 4;
            for (int j = -7; j <= 7; j++) {                                   /* lignes de contour fines, style fond d'ecran Linux */
                int n = 0;
                for (int x = 0; x <= w + step && n < 300; x += step) {
                    double u = (double)(x > w ? w : x) / w;
                    pa[n].X = (float)x; pa[n].Y = (float)(h * 0.62 - h * 0.30 * u * u * (3 - 2 * u) + j * h * 0.050 + sin(u * 4.0 + j * 0.6) * h * 0.012); n++;
                }
                gp_pen_line(g, GPA(12 + (7 - abs(j)) * 2, 90, 170, 240), 1.0f, pa, n);
            }
            pGpDelG(g);
        }
    }
    if (!pAlphaBlend) { HMODULE m = LoadLibraryW(L"msimg32.dll"); if (m) *(FARPROC *)&pAlphaBlend = GetProcAddress(m, "AlphaBlend"); }
    int fh = (int)(w * 0.17); if (fh > (int)(h * 0.30)) fh = (int)(h * 0.30); if (fh < 28) fh = 28;
    HFONT f = CreateFontW(-fh, 0, 0, 0, FW_LIGHT, 0, 0, 0, DEFAULT_CHARSET, 0, 0, ANTIALIASED_QUALITY, 0, L"Segoe UI Light");
    HDC md = CreateCompatibleDC(dc); HFONT of = SelectObject(md, f); SetTextCharacterExtra(md, fh / 14);
    const wchar_t *t = L"P-Lite"; SIZE sz; GetTextExtentPoint32W(md, t, 6, &sz); sz.cx += fh / 10;
    int tw = sz.cx + 8, th = sz.cy + 4;
    BITMAPINFO bi; memset(&bi, 0, sizeof bi); bi.bmiHeader.biSize = sizeof bi.bmiHeader; bi.bmiHeader.biWidth = tw; bi.bmiHeader.biHeight = -th; bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32;
    DWORD *px = NULL; HBITMAP bm = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, (void **)&px, NULL, 0);
    int tx = (w - tw) / 2, ty = (int)(h * 0.47) - th / 2;
    if (bm && px) {
        HGDIOBJ ob = SelectObject(md, bm); memset(px, 0, (size_t)tw * th * 4);
        SetBkMode(md, TRANSPARENT); SetTextColor(md, RGB(255, 255, 255)); TextOutW(md, 4, 2, t, 6); GdiFlush();
        for (int y = 0; y < th; y++) for (int x = 0; x < tw; x++) {
            DWORD m = px[y * tw + x] & 0xFF; if (!m) { px[y * tw + x] = 0; continue; }
            double u = (double)x / tw, v = (double)y / th, br = 1.10 - 0.30 * v;                      /* degrade horizontal bleu -> turquoise, plus clair en haut */
            int r = (int)((23 + (95 - 23) * u) * br), gg = (int)((147 + (238 - 147) * u) * br), b = (int)((209 + (205 - 209) * u) * br);
            if (r > 255) r = 255; if (gg > 255) gg = 255; if (b > 255) b = 255;
            px[y * tw + x] = (m << 24) | ((r * m / 255) << 16) | ((gg * m / 255) << 8) | (b * m / 255);
        }
        BLENDFUNCTION bf = { AC_SRC_OVER, 0, 255, AC_SRC_ALPHA };
        if (pAlphaBlend) pAlphaBlend(dc, tx, ty, tw, th, md, 0, 0, tw, th, bf);
        SelectObject(md, ob);
    }
    SelectObject(md, of); DeleteObject(f); if (bm) DeleteObject(bm); DeleteDC(md);
    /* filet degrade + sous-titre */
    { int ly = ty + th + (int)(fh * 0.12), lw = (int)(tw * 0.62), lx = (w - lw) / 2;
      for (int x = 0; x < lw; x += 2) { double u = (double)x / lw, a = sin(3.14159265 * u); a = a < 0 ? 0 : a;
          COLORREF c = mixc(RGB(5, 18, 38), RGB((int)(23 + 72 * u), (int)(147 + 91 * u), (int)(209 - 4 * u)), 0.15 + 0.85 * a); frect(dc, lx + x, ly, lx + x + 2, ly + (fh > 120 ? 2 : 1), c); }
      HFONT sf = CreateFontW(-(fh / 7 < 11 ? 11 : fh / 7), 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
      HFONT osf = SelectObject(dc, sf); SetTextCharacterExtra(dc, fh / 28 > 2 ? fh / 28 : 2); SetBkMode(dc, TRANSPARENT); SetTextColor(dc, RGB(120, 165, 205));
      RECT sr = { 0, ly + fh / 9, w, ly + fh / 9 + fh / 4 }; DrawTextW(dc, L"LECTEUR  AUDIO  ·  VIDÉO", -1, &sr, DT_CENTER | DT_TOP | DT_SINGLELINE | DT_NOPREFIX);
      SetTextCharacterExtra(dc, 0); SelectObject(dc, osf); DeleteObject(sf); }
}

static LRESULT CALLBACK VizProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps); RECT rc; GetClientRect(h, &rc);
        HDC md = CreateCompatibleDC(dc); HBITMAP bm = CreateCompatibleBitmap(dc, rc.right, rc.bottom); HGDIOBJ old = SelectObject(md, bm);
        if (vizOn) draw_viz(md, rc.right, rc.bottom); else draw_splash(md, rc.right, rc.bottom); BitBlt(dc, 0, 0, rc.right, rc.bottom, md, 0, 0, SRCCOPY);
        SelectObject(md, old); DeleteObject(bm); DeleteDC(md); EndPaint(h, &ps); return 0; }
    case WM_SIZE: InvalidateRect(h, NULL, FALSE); return 0;
    case WM_TIMER: if (wp == 3) InvalidateRect(h, NULL, FALSE); return 0;
    case WM_LBUTTONDOWN: SetFocus(hMain); return 0;
    case WM_LBUTTONDBLCLK: PostMessage(hMain, WM_LAV_FS, 0, 0); return 0;
    case WM_DROPFILES: SendMessage(hMain, m, wp, lp); return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

/* ---------- fenêtre panneau ---------- */
static LRESULT CALLBACK PanelProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: return 1;
    case WM_MOUSEACTIVATE: return MA_NOACTIVATE;
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps); RECT rc; GetClientRect(h, &rc);
        HDC md = CreateCompatibleDC(dc); HBITMAP bm = CreateCompatibleBitmap(dc, rc.right, rc.bottom);
        HGDIOBJ old = SelectObject(md, bm);
        paint_panel(md, rc.right, rc.bottom);
        BitBlt(dc, 0, 0, rc.right, rc.bottom, md, 0, 0, SRCCOPY);
        SelectObject(md, old); DeleteObject(bm); DeleteDC(md); EndPaint(h, &ps); return 0; }
    case WM_MOUSEMOVE: {
        int x = GET_X_LPARAM(lp), y = GET_Y_LPARAM(lp);
        if (dragSeek) { set_seek_x(x); InvalidateRect(h, NULL, FALSE); }
        else if (dragVol) { set_vol_x(x); InvalidateRect(h, NULL, FALSE); }
        else if (dragImg >= 0) { set_img_x(dragImg, x); InvalidateRect(h, NULL, FALSE); }
        else { int nh = hit(x, y); if (nh == H_SEEK || nh == H_VOL) nh = 0;
               if (nh != hover) { hover = nh; InvalidateRect(h, NULL, FALSE); }
               TRACKMOUSEEVENT t = { sizeof t, TME_LEAVE, h, 0 }; TrackMouseEvent(&t); }
        return 0; }
    case WM_MOUSELEAVE: hover = 0; InvalidateRect(h, NULL, FALSE); return 0;
    case WM_LBUTTONDOWN: {
        int x = GET_X_LPARAM(lp), y = GET_Y_LPARAM(lp), t = hit(x, y);
        SetFocus(hMain);
        switch (t) {
        case H_SEEK: if (gDur > 0) { dragSeek = 1; SetCapture(h); set_seek_x(x); InvalidateRect(h, NULL, FALSE); } break;
        case H_VOL: dragVol = 1; SetCapture(h); set_vol_x(x); InvalidateRect(h, NULL, FALSE); break;
        case H_IMG0: case H_IMG1: case H_IMG2: case H_IMG3: dragImg = t - H_IMG0; SetCapture(h); set_img_x(dragImg, x); InvalidateRect(h, NULL, FALSE); break;
        case H_IMGRST: for (int k = 0; k < 4; k++) img_reset(k); InvalidateRect(h, NULL, FALSE); break;
        case H_OPEN: open_dialog(); break;
        case H_PLAY: toggle_pause(); break;
        case H_STOP: cmd("stop", NULL, NULL, NULL); camPrev = 0; playing = 0; viz_update(1); do_layout(); gPos = gDur = -1; nAud = nSub = 0; vidLabel[0] = 0; InvalidateRect(hVideo, NULL, TRUE); InvalidateRect(h, NULL, FALSE); break;
        case H_FS: toggle_fs(); break;
        case H_TOG: toggle_tracks(); break;
        case H_AUD: pick_menu(1); break;
        case H_SUB: pick_menu(0); break;
        case H_CAM: capture_open(); break;
        case H_IPTV: iptv_menu(); break;
        case H_LANG: if (NETMODE()) net_src_menu(); else lang_menu(); break;
        case H_CAT: if (NETMODE()) net_browse(); else cat_menu(); break;
        case H_CHAN: if (NETMODE()) net_media_menu(); else chan_menu(); break;
        }
        return 0; }
    case WM_LBUTTONUP:
        if (dragSeek) {
            ReleaseCapture(); dragSeek = 0; char v[32]; snprintf(v, sizeof v, "%.3f", seekFrac * 100);
            cmd("seek", v, "absolute-percent", NULL); gPos = seekFrac * gDur;
        }
        if (dragVol) { ReleaseCapture(); dragVol = 0; }
        if (dragImg >= 0) { ReleaseCapture(); dragImg = -1; }
        InvalidateRect(h, NULL, FALSE); return 0;
    case WM_RBUTTONDOWN: { int t = hit(GET_X_LPARAM(lp), GET_Y_LPARAM(lp)); if (t >= H_IMG0 && t <= H_IMG3) { img_reset(t - H_IMG0); InvalidateRect(h, NULL, FALSE); } return 0; }       /* clic droit : remet ce reglage a 0 */
    }
    return DefWindowProc(h, m, wp, lp);
}


/* ---------- fenêtre vidéo (hôte de mpv) ---------- */
static LRESULT CALLBACK VideoProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_ERASEBKGND: { RECT r; GetClientRect(h, &r); fill((HDC)wp, &r, RGB(0, 0, 0)); return 1; }
    case WM_PAINT: {
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps); RECT r; GetClientRect(h, &r);
        fill(dc, &r, RGB(0, 0, 0));
        if (!playing) text(dc, L"Ouvrir un fichier (O) ou glisser-déposer", &r, C_DIM, fUI, DT_CENTER);
        EndPaint(h, &ps); return 0; }
    case WM_DROPFILES: SendMessage(hMain, m, wp, lp); return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

/* ---------- fenêtre principale ---------- */
static void make_fonts(void) {
    if (fUI) { DeleteObject(fUI); DeleteObject(fMono); DeleteObject(fSmall); }
    fUI = CreateFontW(-MulDiv(9, dpi, 72), 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    fSmall = CreateFontW(-MulDiv(8, dpi, 72), 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
    fMono = CreateFontW(-MulDiv(9, dpi, 72), 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Consolas");
}

static void key(WPARAM k) {
    switch (k) {
    case VK_SPACE: toggle_pause(); break;
    case 'F': toggle_fs(); break;
    case VK_ESCAPE: if (fullscreen) toggle_fs(); break;
    case 'T': toggle_tracks(); break;
    case 'O': open_dialog(); break;
    case 'M': cmd("cycle", "mute", NULL, NULL); break;
    case VK_LEFT: cmd("seek", "-5", NULL, NULL); break;
    case VK_RIGHT: cmd("seek", "5", NULL, NULL); break;
    case VK_UP: cmd("add", "volume", "5", NULL); break;
    case VK_DOWN: cmd("add", "volume", "-5", NULL); break;
    }
}

static void poll(void) {
    double d;
    if (p_get_property(mpv, "time-pos", MPV_FMT_DOUBLE, &d) == 0) gPos = d; else if (!playing) gPos = -1;
    if (p_get_property(mpv, "duration", MPV_FMT_DOUBLE, &d) == 0) gDur = d; else if (!playing) gDur = -1;
    if (p_get_property(mpv, "volume", MPV_FMT_DOUBLE, &d) == 0 && !dragVol) gVol = d;
    int f;
    if (p_get_property(mpv, "pause", MPV_FMT_FLAG, &f) == 0) gPause = f;
    if (p_get_property(mpv, "mute", MPV_FMT_FLAG, &f) == 0) gMute = f;
    if (playing) {
        char *c = p_get_property_string(mpv, "track-list/count"); int n = c ? atoi(c) : 0; if (c) p_free(c);
        static int brTick, brTries; if (n != lastCount) { brTries = 0; refresh_tracks(); } else if (needBr && brTries < 40 && ++brTick >= 8) { brTick = 0; brTries++; refresh_tracks(); }   /* debits mesurables apres quelques secondes */
    }
    inval();
    POINT p; GetCursorPos(&p);
    if (abs(p.x - lastPt.x) + abs(p.y - lastPt.y) > 6) { lastPt = p; lastMove = GetTickCount(); }
    if (fullscreen && !menuOpen && !dragSeek && !dragVol) {
        HWND fg = GetForegroundWindow();
        int active = fg && (fg == hMain || GetAncestor(fg, GA_ROOTOWNER) == hMain);
        int show = active && lastMove && (GetTickCount() - lastMove < 2500);   /* uniquement si la souris a bougé */
        if (show != barsShown) { barsShown = show; do_layout(); }
    }
}

static LRESULT CALLBACK MainProc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    switch (m) {
    case WM_SIZE: if (hPanelFs) do_layout(); return 0;
    case WM_MOVE: if (hPanelFs && fullscreen) do_layout(); return 0;      /* sans ce return : chute dans WM_GETMINMAXINFO et ecriture a une adresse invalide (plantage en plein ecran) */
    case WM_GETMINMAXINFO: ((MINMAXINFO *)lp)->ptMinTrackSize.x = S(980); ((MINMAXINFO *)lp)->ptMinTrackSize.y = S(380); return 0;
    case WM_ERASEBKGND: return 1;
    case WM_KEYDOWN: key(wp); return 0;
    case WM_TIMER: poll(); net_auto_check(); return 0;
    case WM_LAV_LOADED: {
        playing = 1; refresh_tracks(); do_layout(); InvalidateRect(hVideo, NULL, TRUE);
        if (chanTitle[0]) { wchar_t o[600]; _snwprintf(o, 599, L"%s \u2014 IPTV \u2014 Lecteur A/V", chanTitle); o[599] = 0; SetWindowTextW(h, o); return 0; }
        char *t = p_get_property_string(mpv, "media-title");
        if (t) { wchar_t w[512], o[600]; u8w(t, w, 512); _snwprintf(o, 599, L"%s — Lecteur A/V", w); o[599] = 0; SetWindowTextW(h, o); p_free(t); }
        return 0; }
    case WM_LAV_FS: toggle_fs(); return 0;
    case WM_LAV_ESC: if (fullscreen) toggle_fs(); return 0;
    case WM_LAV_TRACKS: toggle_tracks(); return 0;
    case WM_LAV_OPEN: open_dialog(); return 0;
    case WM_SET_FFONLINE: top_refresh(); return 0;
    case WM_LAV_NEWVER: {
        wchar_t t[200]; _snwprintf(t, 199, L"Une nouvelle version du lecteur est disponible : %s  (actuelle : %s).\n\nL'installer maintenant ?\nVos listes et votre configuration sont conservées.", gNewVer, LAV_VERSION); t[199] = 0;
        if (MessageBoxW(h, t, L"Mise à jour", MB_YESNO | MB_ICONQUESTION) == IDYES) { if (app_install_online(h)) PostMessage(h, WM_CLOSE, 0, 0); }
        else { wchar_t ip[MAX_PATH]; app_ini(ip); WritePrivateProfileStringW(L"capture", L"maj_refus", gNewVer, ip); }
        return 0; }
    case WM_DROPFILES: { wchar_t f[2048]; if (DragQueryFileW((HDROP)wp, 0, f, 2048)) load_file(f); DragFinish((HDROP)wp); return 0; }
    case WM_DPICHANGED: {
        dpi = HIWORD(wp); make_fonts(); RECT *r = (RECT *)lp;
        SetWindowPos(h, NULL, r->left, r->top, r->right - r->left, r->bottom - r->top, SWP_NOZORDER | SWP_NOACTIVATE);
        do_layout(); return 0; }
    case WM_CLOSE: vizStop = 1; cap_shutdown(); if (hCap) DestroyWindow(hCap); DestroyWindow(h); return 0;
    case WM_DESTROY: PostQuitMessage(0); return 0;
    }
    return DefWindowProc(h, m, wp, lp);
}

static DWORD WINAPI ev_thread(LPVOID p) {
    (void)p;
    for (;;) {
        mpv_event *e = p_wait_event(mpv, -1);
        if (e->event_id == EV_SHUTDOWN) break;
        if (e->event_id == EV_FILE_LOADED) PostMessage(hMain, WM_LAV_LOADED, 0, 0);
        else if (e->event_id == EV_CLIENT_MSG && e->data) {
            mpv_event_client_message *c = (mpv_event_client_message *)e->data;
            if (c->num_args >= 1) {
                const char *a = c->args[0];
                if (!strcmp(a, "lav-fs")) PostMessage(hMain, WM_LAV_FS, 0, 0);
                else if (!strcmp(a, "lav-esc")) PostMessage(hMain, WM_LAV_ESC, 0, 0);
                else if (!strcmp(a, "lav-tracks")) PostMessage(hMain, WM_LAV_TRACKS, 0, 0);
                else if (!strcmp(a, "lav-open")) PostMessage(hMain, WM_LAV_OPEN, 0, 0);
            }
        }
    }
    return 0;
}

static HMODULE load_mpv(void) {
    wchar_t dir[MAX_PATH], p[MAX_PATH]; GetModuleFileNameW(NULL, dir, MAX_PATH);
    wchar_t *s = wcsrchr(dir, L'\\'); if (s) *s = 0;
    const wchar_t *names[] = { L"codec\\libmpv-2.dll", L"codec\\mpv-2.dll", L"libmpv-2.dll", L"mpv-2.dll", L"lib\\libmpv-2.dll", L"lib\\mpv-2.dll", L"ffmpeg\\libmpv-2.dll", L"ffmpeg\\mpv-2.dll" };
    SetDllDirectoryW(dir);
    for (int i = 0; i < 8; i++) {
        _snwprintf(p, MAX_PATH - 1, L"%s\\%s", dir, names[i]); p[MAX_PATH - 1] = 0;
        HMODULE m = LoadLibraryExW(p, NULL, LOAD_WITH_ALTERED_SEARCH_PATH); if (m) return m;
    }
    return NULL;
}

#define LOAD(n) do { *(void **)&p_##n = (void *)GetProcAddress(dll, "mpv_" #n); if (!p_##n) return 0; } while (0)
static int bind_mpv(HMODULE dll) {
    LOAD(create); LOAD(initialize); LOAD(set_option_string); LOAD(command); LOAD(get_property);
    LOAD(get_property_string); LOAD(set_property_string); LOAD(wait_event); LOAD(free); LOAD(terminate_destroy);
    return 1;
}

int WINAPI wWinMain(HINSTANCE hi, HINSTANCE hp, LPWSTR cl, int sw) {
    (void)hp; (void)cl; hInst = hi;
    /* thème sombre (menus contextuels, barre de titre) */
    HMODULE ux = LoadLibraryW(L"uxtheme.dll");
    if (ux) { int (WINAPI *f)(int) = (void *)GetProcAddress(ux, MAKEINTRESOURCEA(135)); if (f) f(2);
              void (WINAPI *g)(void) = (void *)GetProcAddress(ux, MAKEINTRESOURCEA(136)); if (g) g(); }

    CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
    HMODULE dll = load_mpv();
    if (dll) { gDll = dll; GetModuleFileNameW(dll, gDllPath, MAX_PATH); wchar_t od[MAX_PATH]; _snwprintf(od, MAX_PATH - 1, L"%s.old", gDllPath); od[MAX_PATH - 1] = 0; DeleteFileW(od); }
    if (!dll) { install_window(1, !ff_present(), 1); return 0; }      /* telecharge et installe libmpv puis relance le lecteur */
    if (!bind_mpv(dll)) {
        MessageBoxW(NULL, L"libmpv-2.dll est invalide ou incompatible (x64 requis).\n\nSupprimez ce fichier : le lecteur proposera de le r\u00e9installer au prochain lancement.", L"Lecteur A/V", MB_ICONERROR);
        return 1;
    }

    { wchar_t o[MAX_PATH]; ff_path(o); wcscat(o, L".old"); DeleteFileW(o); }
    { wchar_t o[MAX_PATH]; GetModuleFileNameW(NULL, o, MAX_PATH); wcscat(o, L".old"); DeleteFileW(o); }
    if (!ff_present() && !ini_i(L"ff_refuse", 0)) {            /* bibliotheque de capture absente du dossier codec */
        int r = install_window(0, 1, 1); if (r == -1) ini_si(L"ff_refuse", 1); else if (r == 1) ini_si(L"ff_refuse", 0);
    }
    WNDCLASSW wc; memset(&wc, 0, sizeof wc);
    wc.hInstance = hi; wc.hCursor = LoadCursor(NULL, IDC_ARROW);
    wc.hIcon = LoadIconW(hi, MAKEINTRESOURCEW(1));
    wc.lpfnWndProc = MainProc; wc.lpszClassName = L"LavMain"; wc.hbrBackground = CreateSolidBrush(RGB(0, 0, 0)); RegisterClassW(&wc);
    wc.hIcon = NULL; wc.lpfnWndProc = PanelProc; wc.lpszClassName = L"LavPanel"; wc.hbrBackground = NULL; RegisterClassW(&wc);
    wc.lpfnWndProc = VideoProc; wc.lpszClassName = L"LavVideo"; RegisterClassW(&wc);
    wc.style = CS_DBLCLKS; wc.lpfnWndProc = VizProc; wc.lpszClassName = L"LavViz"; RegisterClassW(&wc); wc.style = 0;
    wc.lpfnWndProc = TopProc; wc.lpszClassName = L"LavTop"; RegisterClassW(&wc);

    { INITCOMMONCONTROLSEX icc = { sizeof icc, ICC_LISTVIEW_CLASSES | ICC_WIN95_CLASSES }; InitCommonControlsEx(&icc); }
    iptv_init_dir(); load_sel(); net_load(); netGrp = !wcscmp(selList, L"@DOSSIERS") ? 0 : 1;
    hMain = CreateWindowExW(WS_EX_ACCEPTFILES, L"LavMain", L"Lecteur A/V", WS_OVERLAPPEDWINDOW | WS_CLIPCHILDREN,
                            CW_USEDEFAULT, CW_USEDEFAULT, 1100, 700, NULL, NULL, hi, NULL);
    typedef UINT (WINAPI *PGD)(HWND);
    PGD gd = (PGD)GetProcAddress(GetModuleHandleW(L"user32.dll"), "GetDpiForWindow");
    if (gd) dpi = gd(hMain);
    make_fonts();
    SendMessage(hMain, WM_SETICON, ICON_BIG, (LPARAM)LoadImageW(hi, MAKEINTRESOURCEW(1), IMAGE_ICON, GetSystemMetrics(SM_CXICON), GetSystemMetrics(SM_CYICON), 0));
    SendMessage(hMain, WM_SETICON, ICON_SMALL, (LPARAM)LoadImageW(hi, MAKEINTRESOURCEW(1), IMAGE_ICON, GetSystemMetrics(SM_CXSMICON), GetSystemMetrics(SM_CYSMICON), 0));
    BOOL dark = TRUE; HMODULE dwm = LoadLibraryW(L"dwmapi.dll");
    if (dwm) { HRESULT (WINAPI *f)(HWND, DWORD, LPCVOID, DWORD) = (void *)GetProcAddress(dwm, "DwmSetWindowAttribute");
               if (f) { f(hMain, 20, &dark, sizeof dark); f(hMain, 19, &dark, sizeof dark); } }
    SetWindowPos(hMain, NULL, 0, 0, S(1100), S(700), SWP_NOMOVE | SWP_NOZORDER);

    hVideo = CreateWindowExW(WS_EX_ACCEPTFILES, L"LavVideo", NULL, WS_CHILD | WS_VISIBLE | WS_CLIPCHILDREN | WS_CLIPSIBLINGS, 0, 0, 10, 10, hMain, NULL, hi, NULL);
    hViz = CreateWindowExW(WS_EX_ACCEPTFILES, L"LavViz", NULL, WS_CHILD | WS_CLIPSIBLINGS, 0, 0, 10, 10, hMain, NULL, hi, NULL);
    hPanel = CreateWindowExW(0, L"LavPanel", NULL, WS_CHILD | WS_VISIBLE | WS_CLIPSIBLINGS, 0, 0, 10, 10, hMain, NULL, hi, NULL);
    hTop = CreateWindowExW(0, L"LavTop", NULL, WS_CHILD | WS_VISIBLE | WS_CLIPSIBLINGS, 0, 0, 10, 10, hMain, NULL, hi, NULL);
    CloseHandle(CreateThread(NULL, 0, ff_fetch_thread, hMain, 0, NULL));        /* etat de FFmpeg (a jour ?) pour la barre du haut */

    hPanelFs = CreateWindowExW(WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE, L"LavPanel", NULL, WS_POPUP,
                               0, 0, 10, 10, hMain, NULL, hi, NULL);

    mpv = p_create();
    char wid[32]; snprintf(wid, sizeof wid, "%lld", (long long)(intptr_t)hVideo);
    p_set_option_string(mpv, "wid", wid);
    p_set_option_string(mpv, "idle", "yes");
    p_set_option_string(mpv, "vo", "gpu");
    p_set_option_string(mpv, "audio-display", "embedded-first");   /* affiche la jaquette integree si elle existe */
    p_set_option_string(mpv, "profile", "gpu-hq");      /* meilleure qualité de mise à l'échelle */
    p_set_option_string(mpv, "hwdec", "auto-safe");
    p_set_option_string(mpv, "keepaspect", "yes");      /* aucune déformation de l'image */
    p_set_option_string(mpv, "keep-open", "yes");
    p_set_option_string(mpv, "osc", "no");
    p_set_option_string(mpv, "osd-level", "1");
    p_set_option_string(mpv, "input-default-bindings", "yes");
    p_set_option_string(mpv, "input-vo-keyboard", "yes");
    p_set_option_string(mpv, "audio-channels", "auto-safe");
    p_set_option_string(mpv, "sub-auto", "fuzzy");
    p_set_option_string(mpv, "volume-max", "130");
    p_set_option_string(mpv, "cursor-autohide", "1500");
    p_set_option_string(mpv, "network-timeout", "15");
    p_set_option_string(mpv, "user-agent", "VLC/3.0.20 LibVLC/3.0.20");
    p_set_option_string(mpv, "screenshot-directory", "~~desktop/");
    if (p_initialize(mpv) < 0) { MessageBoxW(NULL, L"Initialisation de libmpv impossible.", L"Lecteur A/V", MB_ICONERROR); return 1; }
    cmd("keybind", "f", "script-message lav-fs", NULL);
    cmd("keybind", "MBTN_LEFT_DBL", "script-message lav-fs", NULL);
    cmd("keybind", "ESC", "script-message lav-esc", NULL);
    cmd("keybind", "t", "script-message lav-tracks", NULL);
    cmd("keybind", "o", "script-message lav-open", NULL);
    cmd("keybind", "q", "ignore", NULL); cmd("keybind", "Q", "ignore", NULL);
    hThread = CreateThread(NULL, 0, ev_thread, NULL, 0, NULL);

    ShowWindow(hMain, sw); do_layout();
    SetTimer(hMain, 1, 200, NULL);
    SetFocus(hMain);

    int argc; wchar_t **argv = CommandLineToArgvW(GetCommandLineW(), &argc);
    if (argv && argc > 1) load_file(argv[1]);
    CloseHandle(CreateThread(NULL, 0, app_check_thread, NULL, 0, NULL));   /* nouvelle version sur GitHub ? */

    MSG msg;
    while (GetMessage(&msg, NULL, 0, 0) > 0) { TranslateMessage(&msg); DispatchMessage(&msg); }

    cmd("quit", NULL, NULL, NULL);
    if (hThread) WaitForSingleObject(hThread, 3000);
    p_terminate_destroy(mpv);
    return 0;
}
