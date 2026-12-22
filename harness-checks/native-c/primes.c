#include <stdio.h>

int main(void) {
    static unsigned char composite[10000];
    int count = 0;
    for (int p = 2; p < 10000; p++) {
        if (composite[p]) continue;
        count++;
        for (int i = p * p; i < 10000; i += p)
            composite[i] = 1;
    }
    printf("%d\n", count);
    return 0;
}
