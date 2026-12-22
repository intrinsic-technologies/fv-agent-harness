import Kernel.Proofs.PrepCertPairCompare
import Kernel.Proofs.PrepCertPairNext
import Kernel.Proofs.PrepCertPairLoad

namespace Kernel.Proofs.Direct.PrepCert.Pairs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram}
variable {x : View} {i j : Nat}

theorem pair (d : Data w l e m) (hi : i < total l) (hj : j < i)
    (h : Inner w l m i j 0x20ab2b x) :
    Cert w l (compareCost w l i j + 3) x
      (Inner w l m i (j+1) (if i = j+1 then 0x20aafb else 0x20ab2b)) :=
  (checkPair d hi hj h).bind fun _ next => nextInner d hi hj next

theorem inner (w : InitialWorld) (e : PlatformEnv) (hi : i < total l)
    (left : Nat) (eq : j + left + 1 = i) :
    ∃ n, ∀ {m x}, Data w l e m → Inner w l m i j 0x20ab2b x →
      Cert w l n x (Outer l m i 0x20aafb) := by
  induction left generalizing j with
  | zero =>
    refine ⟨compareCost w l i j + 3,fun d h => ?_⟩
    have last := pair d hi (by omega) h
    rw [ite_eq_left (show i = j + 1 by omega)] at last
    exact last.weaken fun _ post => post.toOuter
  | succ k ih =>
    obtain ⟨n,next⟩ := ih (j := j+1) (by omega)
    refine ⟨compareCost w l i j + 3 + n,fun d h => ?_⟩
    have test := pair d hi (by omega) h
    rw [ite_eq_right (show i ≠ j + 1 by omega)] at test
    exact test.bind fun _ post => next d post

theorem row (w : InitialWorld) (e : PlatformEnv) (hi : i < total l) :
    ∃ n, ∀ {m x}, Data w l e m → Outer l m i 0x20ab0a x →
      Cert w l n x (Outer l m (i+1) (if i+1 = total l then 0x20ab4c else 0x20ab0a)) := by
  cases i with
  | zero =>
    exact ⟨2+5,fun d h => (first h).bind fun _ post => nextOuter d hi post⟩
  | succ k =>
    obtain ⟨n,check⟩ := inner w e hi (j := 0) k (by omega)
    refine ⟨6+(n+5),fun d h => ?_⟩
    exact (load d hi (by omega) h).bind (k := n+5) fun _ g =>
      (check d g).bind (k := 5) fun _ post => nextOuter d hi post

theorem outer (w : InitialWorld) (e : PlatformEnv) (left : Nat) (eq : i + left + 1 = total l) :
    ∃ n, ∀ {m x}, Data w l e m → Outer l m i 0x20ab0a x →
      Cert w l n x (Post m) := by
  induction left generalizing i with
  | zero =>
    obtain ⟨n,body⟩ := row (l := l) w e (i := i) (by omega)
    refine ⟨n,fun d h => ?_⟩
    have last := body d h
    rw [ite_eq_left (show i+1 = total l by omega)] at last
    exact last.weaken fun _ g => ⟨g.ip,g.sp,g.bp,g.ram⟩
  | succ k ih =>
    obtain ⟨n,body⟩ := row (l := l) w e (i := i) (by omega)
    obtain ⟨k,next⟩ := ih (i := i+1) (by omega)
    refine ⟨n+k,fun d h => ?_⟩
    have test := body d h
    rw [ite_eq_right (show i+1 ≠ total l by omega)] at test
    exact test.bind fun _ g => next d g

theorem run (w : InitialWorld) (l : Loader) (e : PlatformEnv) :
    ∃ n, ∀ x : View, l.Valid w e x.ram → Entry.Bank x.ram → x.pc = 0x20aaea →
      x.regs[4] = 0x123fef0 → x.regs[5] = 0x123fff0 →
      Scanned w l l.sources.length x.ram →
      memLoad x.ram 0x123ffb0 64 = bump l.sources.length →
      Cert w l n x (Post x.ram) := by
  obtain ⟨n,checked⟩ := outer (l := l) (i := 0) w e (3 + l.sources.length)
    (by unfold total; omega)
  refine ⟨6+n,fun x hl bank ip sp bp scan count => ?_⟩
  have d : Data w l e x.ram := ⟨hl,bank,scan⟩
  exact (init d ip sp bp count).bind fun _ post => checked d post

end Kernel.Proofs.Direct.PrepCert.Pairs
