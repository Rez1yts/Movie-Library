<div align="center">

# 🎬 Movie Library

### Your movie collection, brought to life.

A personal, poster-style home for the movies and TV shows already sitting on your PC.

Browse your collection, discover details, keep track of what you've watched, and press play when you're ready.

**Your files stay yours. Your library stays local.**


---

## At a glance

- 🎞️ **A visual library** with posters, ratings, cast, trailers, and cinematic stills
- ⭐ **Your own ratings and diary** for keeping track of everything you watch
- ▶️ **Playback through mpv**, including remembering where you left off
- 📊 **Yearly Recap & Wrapped** to look back on your year in film
- 💾 **Local data and backups** — your media files are never moved, renamed, or deleted

> Movie Library is a single-file Python app with no Python dependencies. It runs in its own window and uses TMDB for movie and TV information.


## 📸 Screenshots

Take a look around Movie Library.

### 🏠 Home
<div align="center">
  <img src="screenshots/home-1.png" width="49%">
  <img src="screenshots/home-2.png" width="49%">
  <img src="screenshots/home-3.png" width="49%">
  <img src="screenshots/home-4.png" width="49%">
</div>

### 🎞️ Your Library
<div align="center">
  <img src="screenshots/library.png" width="90%">
</div>

### 📖 Your Diary
<div align="center">
  <img src="screenshots/diary.png" width="90%">
</div>

### 📊 Recap & Wrapped
<div align="center">
  <img src="screenshots/recap-1.png" width="49%">
  <img src="screenshots/recap-2.png" width="49%">
  <img src="screenshots/recap-3.png" width="49%">
  <img src="screenshots/recap-4.png" width="49%">
</div>

### 👤 Profile
<div align="center">
  <img src="screenshots/profile.png" width="90%">
</div>

### 💻 Not on This PC
<div align="center">
  <img src="screenshots/not-on-pc.png" width="90%">
</div>

### 🔥 Trending Movies
<div align="center">
  <img src="screenshots/trending.png" width="90%">
</div>


## What you can do

### 🎞️ Browse your collection

See your movies in one visual library, complete with posters, ratings, cast information, and trailers. Switch between poster artwork and wide stills, then filter or sort by genre, decade, runtime, quality, or watched status.

### 🎬 Give every movie its own page

Open a movie to see its backdrop, rating ring, still gallery, cast, and streaming availability. You can play it, check out the trailer, add it to your watchlist, or give it your own rating.

### ⭐ Rate, log, and remember

Rate a movie with the slider and hit **Log the movie** to save your rating, mark it as watched, and add it to your diary. Your Diary keeps everything organized by date.

### 📖 Look back with Recap & Wrapped

See your yearly viewing stats in **Recap**, or play a full-screen, Spotify Wrapped-style story of your year in film. You can save a summary image, too.

### 🧰 The useful extras

- **Continue watching:** remembers your playback position in mpv.
- **Quality badges:** shows 4K, HDR, audio, and subtitle information detected from file names and nearby files.
- **Duplicate finder:** helps identify movies you have more than once and marks the better copy.
- **Cleanup report:** highlights messy file names and files that failed to match.
- **New-movie detection:** gives newly discovered files a **NEW** badge.
- **Lists, collections, and stats:** keep your library organized and explore your viewing habits.
- **Library quiz:** a little extra fun using your own collection.
- **Letterboxd CSV import/export:** bring in or take out your Letterboxd data.
- **Custom posters:** use the artwork you prefer.
- **Backup & restore:** protect your watched list, ratings, and notes.

---

## Getting started

### What you'll need

| Requirement | Why it's needed |
|---|---|
| Windows 10 or 11 | The app is made and tested for Windows. |
| [mpv](https://mpv.io) | Handles video playback. |
| A free TMDB API key | Fetches posters and movie/TV details. |
| Edge or Chrome | Optional. Used to open the app in its own window without a browser address bar. |
| Python 3.8 or newer | Only needed if you run the `.py` file instead of the `.exe`. |

### Option A — Run the `.exe` (easiest)

1. Download the latest ZIP from the **Releases** page.
2. Extract it somewhere you plan to keep it, such as `C:\MovieLibrary`.
3. Double-click `movie_library.exe`.
4. Windows may show a **Windows protected your PC** warning because the executable isn't code-signed. If you trust the file, click **More info**, then **Run anyway**.

### Option B — Run the Python file

Open a terminal in the project folder and run:

```bash
py movie_library.py
```

## First-time setup

The first setup should take around five minutes. Start by clicking the **gear icon** in the top-right corner to open Settings.

### 1. Set up mpv

Movie Library uses [mpv](https://mpv.io) to play your videos.

You can install it with:

```bash
winget install mpv
```

If **Settings > Tools > TMDB key & tools** says `mpv NOT FOUND`, click **Browse...**, select `mpv.exe`, and click **Save**.

The app can also find mpv automatically if it's in a usual installation location, in your PATH, or next to the app.

### 2. Get a TMDB API key

TMDB provides the posters, images, ratings, cast details, and other information shown in the app.

1. Create a free account at [themoviedb.org](https://www.themoviedb.org).
2. Open **Settings > API** and request an API key. Choose the free personal-use option.
3. Copy the **API Key**.
4. In Movie Library, go to **Settings > Tools > TMDB key & tools**.
5. Paste the key and click **Save key**.

### 3. Add your movie folders

1. Open **Settings > Library > Folders**.
2. Click **Browse...** and choose the folder containing your movies.
3. Add any other movie folders you have.

Subfolders are included automatically, so you don't need to add each one separately.

### 4. Let the library load

Once your folders are added, the app starts fetching posters and details in the background. There's a counter in the bottom-left corner, and titles appear as their information arrives.

Give it a little time, especially if your collection is large.

---

## Using Movie Library

### Home

Your starting point. The home screen brings together a featured-movie banner, **Continue watching**, new and recently added movies, a **Film of the day**, and shelves organized by genre. Select any title to open its page.

### Library

Your full movie collection in one grid. Filter by genre, decade, runtime, quality, or watched status, and sort in different ways.

Use **STILLS / POSTERS** to switch the gallery style. Hover over a poster for quick actions such as play, mark watched, add to a list, or view more information.

### A movie's page

- **Play in mpv** starts the movie. If you stopped watching earlier, it resumes from that position.
- **Slide to rate** lets you set your own rating beneath the TMDB score.
- **Log the movie** saves your rating, marks the movie watched, and adds it to your diary.
- **Watched**, **Watchlist**, and **Trailer** are available beneath the description.
- **Details & tools** opens the full details window. From there, you can use **Fix match** if TMDB selected the wrong title, change the poster, add notes, manage lists, or use **Remove from library**. Removing a title only hides it in the app; it does not delete your file.
- Select a cast member's name to view their profile and other movies featuring them in your library.

### Diary, Recap & Wrapped

Use **+ LOG** in the top bar to log a film you've watched.

- **Diary** lists your logged movies by date.
- **Recap** shows your yearly viewing numbers.
- **Play my Wrapped** turns your year in film into a full-screen story.

You can save a summary image from your Wrapped, too.

### A few more things to try

- **Random:** pick something to watch, with filters for runtime, rating, and genre.
- **Duplicates:** find duplicate movies under **Settings > Library > Duplicates**.
- **Cleanup:** review messy file names and files that couldn't be matched under **Settings > Library > Cleanup**.
- **Backup:** save or restore your watched list, ratings, and notes under **Settings > Tools > Backup**.
- **Keyboard shortcuts:** press `/` to jump to search, use the arrow keys to change the banner, and press `Esc` to close a window.

## Tips for better matching

A little care with file names can make matching much smoother.

- **Include the release year:** `Movie Name (2016).mkv` is the recommended format. The year helps TMDB identify the right title.
- **Keep subtitles nearby:** put subtitle files next to the movie using the same name, such as `Movie Name (2016).en.srt`, or place them in a `Subs` folder.
- **Use a custom poster:** place a file named `poster.jpg` next to a movie to use it as that movie's poster.
- **Include quality details:** words such as `1080p`, `2160p`, `HDR`, `DTS`, and `5.1` in the file name help the app show quality badges.

---

## Your data & privacy

### Where your data lives

The app saves its data next to the program file (the `.py` or `.exe`):

| File or folder | What it contains |
|---|---|
| `config.json` | Your settings, folders, TMDB key, watched list, ratings, and diary. **Keep a backup of this file.** |
| `poster_cache/` | Downloaded posters and details. Safe to delete; the app can download them again. |
| `custom_posters/` | Posters you've selected yourself. |
| `errors.log` | Created only if something goes wrong. |

**Updating:** replace the program file and keep your existing `config.json`.

### A note on privacy

Your movie files and viewing activity stay on your PC. Movie Library only communicates with:

- **TMDB** for movie and TV details and images.
- **YouTube** for trailers.
- **Google Fonts** for the fonts used by the app.

Your media files aren't uploaded anywhere.

---

## Troubleshooting

| Problem | What to try |
|---|---|
| Clicking Play does nothing, or mpv can't be found | Install mpv, then select `mpv.exe` under **Settings > Tools > TMDB key & tools**. |
| No posters appear / `No TMDB key set` | Add your TMDB API key using step 2 in First-time setup. |
| `TMDB rejected your key` | Copy the API Key again, making sure there are no extra spaces. |
| A movie has the wrong poster or details | Open it and choose **Details & tools > Fix match**. |
| A movie or show shows `no match` | Open it and use **Fix match**. Check that the file or folder name contains the correct title. |
| Windows warns about the `.exe` | The file isn't code-signed. Choose **More info > Run anyway**, or run the `.py` file instead. Some antivirus programs may flag PyInstaller applications by mistake. |
| Port already in use | The app automatically picks the next available port. |
| The app window was closed | The app quits by itself shortly afterward. Just start it again. |

If you're still stuck, check `errors.log` if it exists.

## Building the `.exe` yourself

If you'd rather build the executable from the source, install PyInstaller:

```bash
py -m pip install pyinstaller
```

Then run:

```bash
py -m PyInstaller --onefile --noconsole movie_library.py
```

The executable will be created in the `dist` folder.

---

## Credits

A few tools and services help make this project possible:

- [TMDB](https://www.themoviedb.org) — Movie and TV information and images. *This product uses the TMDB API but is not endorsed or certified by TMDB.*
- **JustWatch** — Streaming availability data, provided through TMDB.
- [mpv](https://mpv.io) — Video playback.
- **Google Fonts** — Montserrat and Cinzel, distributed under the SIL Open Font License.

Movie Library is not affiliated with TMDB, mpv, JustWatch, or Letterboxd. It does not provide, host, or download movies or TV shows.

## License

MIT. See [LICENSE](LICENSE).

---

<div align="center">

**Made for the love of movies.** 🍿

</div>
