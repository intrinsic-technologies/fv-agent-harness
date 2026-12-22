/* Run the file to check the compiler and standard output.
 * The sum of the odd numbers from 1 through 9 should be 25. */
#include <stdio.h>

int main(void) {
    int values[] = {1, 3, 5, 7, 9};
    int count = sizeof(values) / sizeof(values[0]);
    int sum = 0;

    for (int i = 0; i < count; ++i) {
        sum += values[i];
    }
    printf("Sum of %d values = %d\n", count, sum);
    return sum != 25;
}
