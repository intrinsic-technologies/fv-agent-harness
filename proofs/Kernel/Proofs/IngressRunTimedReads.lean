import Kernel.Proofs.IngressRunTimed
import Kernel.Proofs.IngressRunReads

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip207573 : LoadAt 0x207573 [0x8b,0x06] 2 32 0 (.base 6 .none) :=
  ⟨IngressFilter.ip207573,rfl⟩

theorem ip207575 : LoadAt 0x207575 [0x8b,0x4f,0x06] 3 32 1 (.base 7 (.d8 0x06)) :=
  ⟨IngressFilter.ip207575,rfl⟩

theorem ip20757d : LoadAt 0x20757d [0x0f,0xb7,0x46,0x04] 4 16 0 (.base 6 (.d8 0x04)) :=
  ⟨IngressFilter.ip20757d,rfl⟩

theorem ip207581 : LoadAt 0x207581 [0x0f,0xb7,0x4f,0x0a] 4 16 1 (.base 7 (.d8 0x0a)) :=
  ⟨IngressFilter.ip207581,rfl⟩

theorem ip20758a : LoadAt 0x20758a [0x8b,0x46,0x06] 3 32 0 (.base 6 (.d8 0x06)) :=
  ⟨IngressFilter.ip20758a,rfl⟩

theorem ip20758d : LoadAt 0x20758d [0x8b,0x0f] 2 32 1 (.base 7 .none) :=
  ⟨IngressFilter.ip20758d,rfl⟩

theorem ip207594 : LoadAt 0x207594 [0x0f,0xb7,0x46,0x0a] 4 16 0 (.base 6 (.d8 0x0a)) :=
  ⟨IngressFilter.ip207594,rfl⟩

theorem ip207598 : LoadAt 0x207598 [0x0f,0xb7,0x4f,0x04] 4 16 1 (.base 7 (.d8 0x04)) :=
  ⟨IngressFilter.ip207598,rfl⟩

theorem ip2075a1 : LoadAt 0x2075a1 [0x0f,0xb6,0x46,0x0c] 4 8 0 (.base 6 (.d8 0x0c)) :=
  ⟨IngressFilter.ip2075a1,rfl⟩

theorem ip2075a8 : LoadAt 0x2075a8 [0x0f,0xb6,0x4e,0x0d] 4 8 1 (.base 6 (.d8 0x0d)) :=
  ⟨IngressFilter.ip2075a8,rfl⟩

theorem ip2075b6 : LoadAt 0x2075b6 [0x0f,0xb6,0x46,0x0e] 4 8 0 (.base 6 (.d8 0x0e)) :=
  ⟨IngressFilter.ip2075b6,rfl⟩

theorem ip2075c0 : LoadAt 0x2075c0 [0x0f,0xb6,0x46,0x14] 4 8 0 (.base 6 (.d8 0x14)) :=
  ⟨IngressFilter.ip2075c0,rfl⟩

theorem ip2075c7 : LoadAt 0x2075c7 [0x0f,0xb6,0x4e,0x15] 4 8 1 (.base 6 (.d8 0x15)) :=
  ⟨IngressFilter.ip2075c7,rfl⟩

theorem ip2075d5 : LoadAt 0x2075d5 [0x0f,0xb6,0x46,0x17] 4 8 0 (.base 6 (.d8 0x17)) :=
  ⟨IngressFilter.ip2075d5,rfl⟩

theorem ip2075df : LoadAt 0x2075df [0x0f,0xb6,0x46,0x1a] 4 8 0 (.base 6 (.d8 0x1a)) :=
  ⟨IngressFilter.ip2075df,rfl⟩

theorem ip2075e6 : LoadAt 0x2075e6 [0x0f,0xb6,0x4e,0x1b] 4 8 1 (.base 6 (.d8 0x1b)) :=
  ⟨IngressFilter.ip2075e6,rfl⟩

theorem ip2075ef : LoadAt 0x2075ef [0x0f,0xb6,0x4e,0x1c] 4 8 1 (.base 6 (.d8 0x1c)) :=
  ⟨IngressFilter.ip2075ef,rfl⟩

theorem ip2075f8 : LoadAt 0x2075f8 [0x0f,0xb6,0x4e,0x1d] 4 8 1 (.base 6 (.d8 0x1d)) :=
  ⟨IngressFilter.ip2075f8,rfl⟩

theorem ip2075fe : LoadAt 0x2075fe [0x8b,0x4f,0x10] 3 32 1 (.base 7 (.d8 0x10)) :=
  ⟨IngressFilter.ip2075fe,rfl⟩

theorem ip207606 : LoadAt 0x207606 [0x0f,0xb6,0x46,0x1e] 4 8 0 (.base 6 (.d8 0x1e)) :=
  ⟨IngressFilter.ip207606,rfl⟩

theorem ip20760d : LoadAt 0x20760d [0x0f,0xb6,0x4e,0x1f] 4 8 1 (.base 6 (.d8 0x1f)) :=
  ⟨IngressFilter.ip20760d,rfl⟩

theorem ip207616 : LoadAt 0x207616 [0x0f,0xb6,0x4e,0x20] 4 8 1 (.base 6 (.d8 0x20)) :=
  ⟨IngressFilter.ip207616,rfl⟩

theorem ip20761f : LoadAt 0x20761f [0x0f,0xb6,0x4e,0x21] 4 8 1 (.base 6 (.d8 0x21)) :=
  ⟨IngressFilter.ip20761f,rfl⟩

theorem ip207625 : LoadAt 0x207625 [0x8b,0x4f,0x0c] 3 32 1 (.base 7 (.d8 0x0c)) :=
  ⟨IngressFilter.ip207625,rfl⟩

theorem ip20762d : LoadAt 0x20762d [0x0f,0xb6,0x46,0x22] 4 8 0 (.base 6 (.d8 0x22)) :=
  ⟨IngressFilter.ip20762d,rfl⟩

theorem ip207634 : LoadAt 0x207634 [0x0f,0xb6,0x4e,0x23] 4 8 1 (.base 6 (.d8 0x23)) :=
  ⟨IngressFilter.ip207634,rfl⟩

theorem ip20763a : LoadAt 0x20763a [0x0f,0xb7,0x4f,0x14] 4 16 1 (.base 7 (.d8 0x14)) :=
  ⟨IngressFilter.ip20763a,rfl⟩

theorem ip207643 : LoadAt 0x207643 [0x0f,0xb6,0x46,0x10] 4 8 0 (.base 6 (.d8 0x10)) :=
  ⟨IngressFilter.ip207643,rfl⟩

theorem ip20764a : LoadAt 0x20764a [0x0f,0xb6,0x4e,0x11] 4 8 1 (.base 6 (.d8 0x11)) :=
  ⟨IngressFilter.ip20764a,rfl⟩

theorem ip20767b : LoadAt 0x20767b [0x0f,0xb6,0x46,0x2e] 4 8 0 (.base 6 (.d8 0x2e)) :=
  ⟨IngressFilter.ip20767b,rfl⟩

theorem ip2076a1 : LoadAt 0x2076a1 [0x0f,0xb6,0x04,0x0e] 4 8 0 (.sib 6 (some 1) 0 .none) :=
  ⟨IngressFilter.ip2076a1,rfl⟩

theorem ip2076ab : LoadAt 0x2076ab [0x0f,0xb6,0x44,0x0e,0x01] 5 8 0 (.sib 6 (some 1) 0 (.d8 0x01)) :=
  ⟨IngressFilter.ip2076ab,rfl⟩

theorem ip2076ea : LoadAt 0x2076ea [0x0f,0xb6,0x46,0x1a] 4 8 0 (.base 6 (.d8 0x1a)) :=
  ⟨IngressFilter.ip2076ea,rfl⟩

theorem ip2076f1 : LoadAt 0x2076f1 [0x0f,0xb6,0x4e,0x1b] 4 8 1 (.base 6 (.d8 0x1b)) :=
  ⟨IngressFilter.ip2076f1,rfl⟩

theorem ip2076fa : LoadAt 0x2076fa [0x0f,0xb6,0x46,0x1c] 4 8 0 (.base 6 (.d8 0x1c)) :=
  ⟨IngressFilter.ip2076fa,rfl⟩

theorem ip207701 : LoadAt 0x207701 [0x0f,0xb6,0x4e,0x1d] 4 8 1 (.base 6 (.d8 0x1d)) :=
  ⟨IngressFilter.ip207701,rfl⟩

theorem ip20770a : LoadAt 0x20770a [0x0f,0xb6,0x46,0x1e] 4 8 0 (.base 6 (.d8 0x1e)) :=
  ⟨IngressFilter.ip20770a,rfl⟩

theorem ip207711 : LoadAt 0x207711 [0x0f,0xb6,0x4e,0x1f] 4 8 1 (.base 6 (.d8 0x1f)) :=
  ⟨IngressFilter.ip207711,rfl⟩

theorem ip20771a : LoadAt 0x20771a [0x0f,0xb6,0x46,0x20] 4 8 0 (.base 6 (.d8 0x20)) :=
  ⟨IngressFilter.ip20771a,rfl⟩

theorem ip207721 : LoadAt 0x207721 [0x0f,0xb6,0x4e,0x21] 4 8 1 (.base 6 (.d8 0x21)) :=
  ⟨IngressFilter.ip207721,rfl⟩

theorem ip207748 : LoadAt 0x207748 [0x42,0x0f,0xb6,0x0c,0x1e] 5 8 1 (.sib 6 (some 11) 0 .none) :=
  ⟨IngressFilter.ip207748,rfl⟩

theorem ip207762 : LoadAt 0x207762 [0x42,0x0f,0xb6,0x4c,0x1e,0x01] 6 8 1 (.sib 6 (some 11) 0 (.d8 0x01)) :=
  ⟨IngressFilter.ip207762,rfl⟩

theorem ip207787 : LoadAt 0x207787 [0x42,0x0f,0xb6,0x0c,0x1e] 5 8 1 (.sib 6 (some 11) 0 .none) :=
  ⟨IngressFilter.ip207787,rfl⟩

end Kernel.Proofs.Direct.IngressFilter.Timed
