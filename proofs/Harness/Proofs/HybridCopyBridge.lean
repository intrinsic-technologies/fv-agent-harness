import Harness.Proofs.HybridCopyLoop

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}
open Pipes (Area Back HoldsBytes)

theorem Resident.move (res : Resident mem pa n) (a : Span mem who buf n d pa)
    (hi : High mem' mem) : Resident mem' pa n := by
  intro j hj
  rw [hi _ (.inr (a.bounds hj).1)]
  exact res j hj

theorem userRange (a : Span mem who buf n d pa) (res : Resident mem pa n) :
    Range mem (bytes pa) n := by
  refine ⟨fun _ h => .inr (a.bounds h),res,?_⟩
  intro j hj
  rw [bytes_zero]
  exact a.linear hj

theorem scratch_apart (a : Span mem who buf n d pa) (cap : n ≤ chunkMax)
    (hi : i < n) (hj : j < n) : Pipes.scratch i ≠ bytes pa j := by
  have h1 := Pipes.scratchVal (Nat.lt_of_lt_of_le hi cap)
  have h2 := (a.bounds hj).1
  unfold chunkMax at cap
  intro eq
  rw [eq] at h1
  omega

theorem fromBatch {pipe : Harness.Pipe} (a : Span mem who buf n false pa)
    (cap : n ≤ chunkMax) (area : Area mem pipe) (res : Resident mem pa n) :
    Batch mem (bytes pa) Pipes.scratch n := by
  refine ⟨userRange a res,scratch_range area cap,fun _ hi _ hj eq =>
    scratch_apart a cap hj hi eq.symm,?_⟩
  intro i hi j hj eq
  have h1 := Pipes.scratchVal (Nat.lt_of_lt_of_le hi cap)
  have h2 := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
  rw [eq] at h1
  omega

theorem toBatch {pipe : Harness.Pipe} (a : Span mem who buf n true pa)
    (cap : n ≤ chunkMax) (area : Area mem pipe) (res : Resident mem pa n) :
    Batch mem Pipes.scratch (bytes pa) n := by
  refine ⟨scratch_range area cap,userRange a res,fun _ hi _ hj => scratch_apart a cap hi hj,?_⟩
  intro i hi j hj eq
  have h := a.noWrap
  have e : num i = num j := by
    unfold bytes at eq
    rw [BitVec.add_comm pa,BitVec.add_comm pa (num j)] at eq
    exact (BitVec.add_sub_cancel (num i) pa).symm.trans
      ((congrArg (fun x => x - pa) eq).trans (BitVec.add_sub_cancel (num j) pa))
  have z := congrArg BitVec.toNat e
  rw [wordNat (by omega),wordNat (by omega)] at z
  exact z

theorem fromBegins (pa : Word) : Begins false pa 0x629980 (bytes pa) Pipes.scratch :=
  ⟨by simp [bytes_zero],by
    simp only [Bool.false_eq_true, ↓reduceIte, Pipes.scratch]
    rw [show (0x629980 : Word) + BitVec.ofNat 64 0 = 0x629980 from by decide,
      virtualAt, ite_eq_left (by decide)]⟩

theorem toBegins (pa : Word) : Begins true pa 0x629980 Pipes.scratch (bytes pa) :=
  ⟨by
    simp only [↓reduceIte, Pipes.scratch]
    rw [show (0x629980 : Word) + BitVec.ofNat 64 0 = 0x629980 from by decide,
      virtualAt, ite_eq_left (by decide)],by simp [bytes_zero]⟩

theorem copy_from_user {pipe : Harness.Pipe} (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret sp (Roles.procAddr who) 0x629980 buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : Context r k root who buf n false pa)
    (area : Area (r.state k).cpu.external pipe) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+copyCost buf n
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧
      Moved r k l (bytes pa) Pipes.scratch n (StackPart sp) :=
  procedure (d := false) (buf := buf) o a low room ctx.map ctx.words ctx.span pos cap
    (fromBatch ctx.span cap area ctx.resident) (fromBegins pa)

theorem copy_to_user {pipe : Harness.Pipe} (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : Context r k root who buf n true pa)
    (area : Area (r.state k).cpu.external pipe) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+copyCost buf n
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧
      Moved r k l Pipes.scratch (bytes pa) n (StackPart sp) :=
  procedure (d := true) (buf := buf) o a low room ctx.map ctx.words ctx.span pos cap
    (toBatch ctx.span cap area ctx.resident) (toBegins pa)

theorem crossCost (low : hugeVaBase ≤ buf.toNat) (cross : hugeFollowing buf.toNat < buf.toNat+n) :
    visits buf n = 2 ∧ checkCost buf n = 77 ∧ copyCost buf n = 295 + 5*n := by
  have nb : ¬Hybrid.baseWindow buf.toNat := by
    unfold Hybrid.baseWindow USER_VA_BASE userWindowSize
    unfold hugeVaBase at low
    omega
  have count : visits buf n = 2 := by
    unfold visits
    apply ite_eq_left
    unfold hugeFollowing hugePageSize at cross
    have h : buf.toNat / 4096 / 512 = buf.toNat / 2097152 := Nat.div_div_eq_div_mul _ _ _
    omega
  refine ⟨count,?_,?_⟩
  · rw [checkCost,probeCost,ite_eq_right nb,ite_eq_left cross]
  · rw [copyCost,entryCost,probeCost,ite_eq_right nb,ite_eq_left cross,loopCost,count,
      leafCost,ite_eq_right nb]
    omega

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
