type
  TColor = record
    r: char;
    g: char;
    b: char;
    a: char;
  end;

  TTexture = record
    id: int32;
    width: int32;
    height: int32;
    mipmaps: int32;
    format: int32;
  end;

  TRectangle = record
    x: single;
    y: single;
    width: single;
    height: single;
  end;

  TVector2 = record
    x: single;
    y: single;
  end;

  TItem = record
    x: single;
    y: single;
    rot: single; // rotation in degrees
  end;

  TChar = char;
  PChar = ^char;
  PVoid = ^void;

extern var printChar : (char): void;
extern var printInteger : (int32): void;
extern var printSingle : (single): void;
extern var printString : (^char): void;
extern var InitWindow : (int32, int32, ^char): void;
extern var CloseWindow : (): void;
extern var SetTargetFPS : (int32): void;
extern var WindowShouldClose : (): boolean;
extern var BeginDrawing : (): void;
extern var EndDrawing : (): void;
extern var ClearBackground : (TColor): void;
extern var DrawText : (^char, int32, int32, int32, TColor): void;
extern var LoadTexture : (^char): TTexture;
extern var DrawTexture : (TTexture, int32, int32, TColor): void;
extern var DrawTexturePro : (TTexture, TRectangle, TRectangle, TVector2, single, TColor): void;
extern var IsKeyDown : (int32): boolean;
extern var malloc : (int64): ^void;
extern var free : (^void): void;
extern var randomFloat : (single, single): single;
extern var CheckCollisionRecs : (TRectangle, TRectangle): boolean;
extern var MeasureText : (^char, int32): int32;

procedure printTexture(texture: TTexture);
begin
  printString(@"Texture id: ");
  printInteger(texture.id);
  printString(@" width: ");
  printInteger(texture.width);
  printString(@" height: ");
  printInteger(texture.height);
  printString(@" mipmaps: ");
  printInteger(texture.mipmaps);
  printString(@" format: ");
  printInteger(texture.format);
  printChar('\n');
end

procedure printRectangle(rect: TRectangle);
begin
  printString(@"Rectangle x: ");
  printSingle(rect.x);
  printString(@" y: ");
  printSingle(rect.y);
  printString(@" width: ");
  printSingle(rect.width);
  printString(@" height: ");
  printSingle(rect.height);
  printChar('\n');
end

var
  KEY_RIGHT: int64;
  KEY_LEFT: int64;
  KEY_DOWN: int64;
  KEY_UP: int64;
  KEY_ENTER: int64;
  RAYWHITE : TColor;
  LIGHTGRAY : TColor;
  YELLOW : TColor;
  background : TTexture;
  playerSprite : TTexture;
  playerSpriteRect : TRectangle;
  playerRect : TRectangle;
  itemSprite : TTexture;
  itemSpriteRect : TRectangle;
  itemPositions : array[0..5] of TItem;
  itemSpeed : single;
  width : int32;
  height : int32;
  width_float: single;
  height_float: single;
  score : int64;
  gameOver : boolean;

function NumDigits(number: int64): int64;
begin
  NumDigits := 1;
  while number > 9 do begin
    NumDigits := NumDigits + 1;
    number := number / 10;
  end;
end

function Itoa(number: int64): ^char;
begin
  var len : int64 := NumDigits(number);
  var str : ^char := PChar(malloc(len + 1));
  var index : ^char := str + PChar(len);
  index^ := '\x00';
  if number = 0 then begin
    str^ := '0';
  end
  else begin
    while number <> 0 do begin
      // TODO: add modulo operation
      var digit : char := TChar(48 + number - (number / 10) * 10);
      len := len - 1;
      index := str + PChar(len);
      index^ := digit;
      number := number / 10;
    end;
  end;
  Itoa := str;
end

procedure UpdateGame();
begin
  var itemRect : TRectangle;
  itemRect := itemSpriteRect;
  if not gameOver then
  begin
    if IsKeyDown(KEY_LEFT) then begin
      playerRect.x := playerRect.x - 13.0;
      if playerSpriteRect.width < 0.0 then begin
        playerSpriteRect.width := 0.0 - playerSpriteRect.width;
      end;
    end;
    if IsKeyDown(KEY_RIGHT) then begin
      playerRect.x := playerRect.x + 13.0;
      if playerSpriteRect.width > 0.0 then begin
        playerSpriteRect.width := 0.0 - playerSpriteRect.width;
      end;
    end;
    var i : int64 := 0;
    while i < 5 do
    begin
      itemPositions[i].y := itemPositions[i].y + 3.0 + itemSpeed;
      itemPositions[i].rot := itemPositions[i].rot + 2.0;
      itemRect.x := itemPositions[i].x;
      itemRect.y := itemPositions[i].y;
      itemRect.height := 150.0;
      if CheckCollisionRecs(playerRect, itemRect) then
      begin
        if itemSpeed < 6.0 then
          itemSpeed := itemSpeed + 1.0 / 10.0;
        score := score + 10;
        itemPositions[i].x := randomFloat(0.0, width_float - 20.0);
        itemPositions[i].y := 0.0 - 300.0;
        printString(@"Respawning to x: ");
        printSingle(itemPositions[i].x);
        printString(@" and y: ");
        printSingle(itemPositions[i].y);
        printChar('\n');
      end
      else if itemPositions[i].y > height_float then
      begin
        gameOver := true;
      end;
      i := i + 1;
    end;
  end
  else begin
    if IsKeyDown(KEY_ENTER) then begin
      itemSpeed := 0.0;
      score := 0;
      gameOver := false;
    end;
    var i : int64 := 0;
    while i < 5 do
    begin
      itemPositions[i].x := randomFloat(0.0, width_float - 20.0);
      itemPositions[i].y := 0.0 - 300.0;
      i := i + 1;
    end;
  end;
end

procedure DrawTextMiddle(text: ^char, size: int32, color: TColor, offsetX: int32, offsetY: int32);
begin
  var middleX : int32 := width / 2;
  var middleY : int32 := height / 2;
  var textSizeX : int32 := MeasureText(text, size);
  var startX : int32 := (width - textSizeX) / 2;
  var startY : int32 := (height - size) / 2;
  DrawText(text, startX + offsetX, startY + offsetY, size, color);
end

procedure DrawGame();
begin
  var origin: TVector2;
  origin.x := 0.0;
  origin.y := 0.0;

  var itemRect : TRectangle;
  itemRect := itemSpriteRect;

  BeginDrawing();
    ClearBackground(RAYWHITE);
    DrawTexture(background, 0, 0, RAYWHITE);

    DrawText(@"Score: ", 20, 20, 30, LIGHTGRAY);
    var scoreText : ^char := Itoa(score);
    DrawText(scoreText, 130, 20, 30, LIGHTGRAY);
    free(PVoid(scoreText));
    DrawTexturePro(playerSprite, playerSpriteRect, playerRect, origin, 0.0, RAYWHITE);
    if gameOver then
    begin
      DrawTextMiddle(@"GAME OVER", 50, YELLOW, 0, 0);
      DrawTextMiddle(@"Press Enter to continue", 30, YELLOW, 0, 50);
    end
    else begin
      var i : int64 := 0;
      while i < 5 do
      begin
        itemRect.x := itemPositions[i].x;
        itemRect.y := itemPositions[i].y;
        origin.x := itemRect.width / 2.0;
        origin.y := itemRect.height / 2.0;
        DrawTexturePro(itemSprite, itemSpriteRect, itemRect, origin, itemPositions[i].rot, RAYWHITE);
        i := i + 1;
      end;
    end;
  EndDrawing();
end

begin
  KEY_RIGHT := 262;
  KEY_LEFT := 263;
  KEY_DOWN := 264;
  KEY_UP := 265;
  KEY_ENTER := 257;
  RAYWHITE.r := '\xF5';
  RAYWHITE.g := '\xF5';
  RAYWHITE.b := '\xF5';
  RAYWHITE.a := '\xFF';
  LIGHTGRAY.r := '\xC8';
  LIGHTGRAY.g := '\xC8';
  LIGHTGRAY.b := '\xC8';
  LIGHTGRAY.a := '\xFF';
  YELLOW.r := '\xFF';
  YELLOW.g := '\xFF';
  YELLOW.b := '\x00';
  YELLOW.a := '\xFF';
  width := 800;
  height := 600;
  width_float := 800.0;
  height_float := 600.0;
  score := 0;
  gameOver := false;

  playerSpriteRect.x := 0.0;
  playerSpriteRect.y := 0.0;
  playerSpriteRect.width := 178.0;
  playerSpriteRect.height := 288.0;
  printRectangle(playerSpriteRect);

  itemSpriteRect.x := 0.0;
  itemSpriteRect.y := 0.0;
  itemSpriteRect.width := 150.0;
  itemSpriteRect.height := 186.0;
  printRectangle(itemSpriteRect);

  playerRect := playerSpriteRect;
  playerRect.x := 190.0;
  playerRect.y := 600.0 - 288.0;
  printRectangle(playerRect);

  var i : int64 := 0;
  while i < 5 do
  begin
    itemPositions[i].x := randomFloat(0.0, width_float - 20.0);
    itemPositions[i].y := 0.0 - 300.0;
    i := i + 1;
  end;
  itemSpeed := 0.0;

  InitWindow(width, height, @"raylib window");
  SetTargetFPS(60);

  background := LoadTexture(@"background.png");

  playerSprite := LoadTexture(@"sprite.png");
  printTexture(playerSprite);

  itemSprite := LoadTexture(@"item.png");
  printTexture(itemSprite);

  while not WindowShouldClose() do
  begin
    UpdateGame();
    DrawGame();
  end;
  CloseWindow();
end