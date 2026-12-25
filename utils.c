#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

void printInteger(int num)
{
    printf("%d", num);
}

void printInteger64(int64_t num)
{
    printf("%ld", num);
}

void printSingle(float num)
{
    printf("%f", num);
}

void printDouble(double num)
{
    printf("%f", num);
}

void printChar(char ch)
{
    printf("%c", ch);
}

void printString(char *str)
{
    printf("%s", str);
}

float randomFloat(float min, float max)
{
    return min + (rand() / (RAND_MAX + 1.0)) * (max - min);
}