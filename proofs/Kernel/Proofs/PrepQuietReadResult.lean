import Kernel.Proofs.PrepQuietReadFileRun
import Kernel.Proofs.PrepQuietReadLookup

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
local notation "lm" => KernelLinkMap.pinned

structure Used (i : Fin 16) (x : View) (j : Fin 128) : Prop where
  lookup : ∃ d : Fin 32, x.regs[6] = bump d.val ∧
    (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1

inductive ReadEffect (i : Fin 16) (s ret : Addr) (x z : View) : Prop where
  | stopped {v : Addr} : Stopped s ret v x z → ReadEffect i s ret x z
  | regular {j : Fin 128} : Used i x j → tag x.ram j = 1 → mode x.ram j ≠ 1 →
      Advanced i j s ret (bump (actual x j)) x z → ReadEffect i s ret x z
  | pipe {j : Fin 128} {p : Fin 16} : Used i x j → tag x.ram j = 3 →
      (object x.ram j).toNat = p.val → 0 < amount x p →
      Piped i p s ret (amount x p) x z → ReadEffect i s ret x z

structure Post (i : Fin 16) (s ret : Addr) (x z : View) : Prop where
  back : Returned s ret z.regs[0] x z
  effect : ReadEffect i s ret x z
  keep : ∀ a, (peek x.ram a).isSome → (peek z.ram a).isSome

variable {i p : Fin 16} {s ret v : Addr} {x y z : View} {j : Fin 128} {n : Nat}

theorem Returned.at_result (back : Returned s ret v x z) : Returned s ret z.regs[0] x z := by
  rw [back.result]
  exact back

theorem ReadEffect.back (eff : ReadEffect i s ret x z) : Returned s ret z.regs[0] x z := by
  cases eff with
  | stopped r => exact r.back.at_result
  | regular _ _ _ r => exact r.back.at_result
  | pipe _ _ _ _ r => exact r.back.at_result

theorem ReadEffect.of_file (used : Used i x j) (tagged : tag x.ram j = 1)
    (r : FileResult i j s ret x z) : ReadEffect i s ret x z := by
  unfold FileResult at r
  split at r
  · exact .stopped r
  · rename_i ok
    split at r
    · unfold FileCopyResult at r
      split at r
      · exact .regular used tagged ok r
      · exact .stopped r
    · exact .stopped r

theorem ReadEffect.of_pipe (used : Used i x j) (tagged : tag x.ram j = 3)
    (obj : (object x.ram j).toNat = p.val)
    (r : PipeResult i p s ret x z) : ReadEffect i s ret x z := by
  unfold PipeResult at r
  split at r
  · exact .stopped r
  · rename_i nz
    split at r
    · exact .stopped r
    · rename_i ne
      split at r
      · exact .pipe used tagged obj (amount_pos nz ne) r
      · exact .stopped r

end Kernel.Proofs.Direct.SlotModel.SysRead
