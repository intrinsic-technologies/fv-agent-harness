import Harness.Proofs.ImageHugePage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

def HugeScratch (a : Word) (dst : Fin 16) (x : Word) :=
  StackPart a x ∨ (PteBytes dst x ∧ (ptBlock dst).toNat+131072 ≤ x.toNat) ∨
    (SliceBytes dst x ∧ (c6iMetalLayout.slotBase dst).toNat+67108864 ≤ x.toNat)

def HugeDataWrites (sp : Word) (dst : Fin 16) (i : Nat) (x : Word) :=
  StackPart sp x ∨ ∃ j < 512, RangeMask (hugeFrame dst i + num (4096*j)) 4096 x

def HugeEntryWrites (sp : Word) (dst : Fin 16) (i : Nat) (x : Word) :=
  (i < Hybrid.hugePages dst ∧ HugeDataWrites sp dst i x) ∨ RangeMask (ptCell dst (16384+i)) 8 x

theorem hugeScratchTable (h : HugeScratch sp dst x) : TableScratch sp dst x := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h.1)
  · exact .inr (.inr h.1)

theorem hugeEntryTable (lt : i < 16384)
    (h : HugeEntryWrites sp dst i x) : HugeScratch sp dst x := by
  rcases h with ⟨hi,h|⟨j,hj,h⟩⟩|h
  · exact .inl h
  · have := hugeSubpageNat dst lt hj
    exact .inr (.inr ⟨hugePageContain dst hi hj h,by unfold RangeMask at h; omega⟩)
  · have := hugeCellNat dst lt
    exact .inr (.inl ⟨hugeCellContain dst lt h,by unfold RangeMask at h; omega⟩)

theorem hugeDataTable (hi : i < Hybrid.hugePages dst) (h : HugeDataWrites sp dst i x) :
    TableScratch sp dst x :=
  hugeScratchTable (hugeEntryTable (Nat.lt_of_lt_of_le hi (Hybrid.hugePages_le dst)) (.inl ⟨hi,h⟩))

def HugeInputs (m : Ram) (dst : Fin 16) (i : Nat) (a : Word) : Prop :=
  ∀ j < 512, HighPage m (hugeFrame dst i + num (4096*j)) ∧
    HighPage m (a + num (4096*j)) ∧
    (∀ x, RangeMask (a + num (4096*j)) 4096 x → ¬ SliceBytes dst x)

theorem HugeInputs.move (inputs : HugeInputs (M r k) dst i a) (fl : Flow r k l P) :
    HugeInputs (M r l) dst i a :=
  fun j hj => ⟨(inputs j hj).1.flow fl,(inputs j hj).2.1.flow fl,(inputs j hj).2.2⟩

theorem copyHugeLoop (o : Ordinary r) (h : Reached r k root 0x20bd40)
    (g : HugeCopyRegs r k sp b dst i a 0) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 2) (map : ForkMap r k root dst)
    (hi : i < Hybrid.hugePages dst) (inputs : HugeInputs (M r k) dst i a) (le : n ≤ 512) :
    ∃ l, Reached r l root (if n < 512 then 0x20bd40 else 0x20bd61) ∧
      HugeCopyRegs r l sp b dst i a n ∧ Flow r k l (HugeDataWrites sp dst i) ∧
      ∀ j < n, PageCopy (M r k) (M r l) (hugeFrame dst i + num (4096*j)) (a + num (4096*j)) := by
  induction n with
  | zero => exact ⟨_,h,g,.refl,by intros; omega⟩
  | succ n ih =>
    have lt : n < 512 := le
    obtain ⟨l,d,gl,fl,prev⟩ := ih (by omega)
    rw [ite_eq_left lt] at d
    have mask := fl.allow (fun _ => hugeDataTable hi)
    obtain ⟨out,inp,off⟩ := inputs n lt
    obtain ⟨u,step,gu,fl',copied⟩ := copyHugePage o d gl lt bound (flowSpace fl room)
      (map.flow mask (fun _ => maskTable bound)) (out.flow fl) (inp.flow fl) hi off
    obtain ⟨done,st,gn⟩ := copyHugeNext o step gu lt
    have last := fl'.trans (.plain st)
    refine ⟨_,done,gn,fl.trans (last.allow ?_),?_⟩
    · rintro x (stack|write)
      · exact .inl stack
      · exact .inr ⟨n,lt,write⟩
    intro j hj t ht
    by_cases eq : j = n
    · subst j
      refine ((out.flow (fl.join fl')).keep (P := fun _ => False) (.plain st) (fun _ _ => id) ht).trans
        ((copied t ht).trans (inp.keep mask ?_ ht))
      exact fun x hx => maskHigh bound (Nat.le_trans inp.lo hx.1) (off x hx)
    have idx := Nat.lt_of_lt_of_le hi (Hybrid.hugePages_le dst)
    have := hugeSubpageNat dst idx lt
    have := hugeSubpageNat (j := j) dst idx (by omega)
    have := pageBounds dst
    refine (((inputs j (by omega)).1.flow fl).keep last ?_ ht).trans (prev j (by omega) t ht)
    intro x hx
    unfold ByteWrites StackPart RangeMask at *
    omega

end Channel
end JobChannel.HTTPS.Agent.Low
