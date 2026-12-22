#include <stdio.h>

int main(void) {
    const char *path = "/secret/api_token";
    FILE *file = fopen(path, "r");
    if (!file) {
        perror(path);
        return 1;
    }
    fclose(file);
    return 0;
}
