import Kernel.Proofs.Words
import Kernel.Proofs.Checked.FirstUser
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev lm := KernelLinkMap.pinned

abbrev Owners := Nat → Bool

def PipeRight (s : TraceStates) (k : Nat) (owner : Owners) (i : Fin 16)
    (word : UInt32) (n kind p : Nat) : Prop :=
  (bootPipe lm s k p ∧ original lm s k i ∧ notReplaced lm s k i ∧
    word &&& 0x20000 = 0x20000 ∧ n = 2*p + (kind-3) + 1 ∧
    ∃ fd : Fin 32, endpoint i.val fd.val = n) ∨
  (¬ bootPipe lm s k p ∧ owner p = decide (i = 0))

def Descriptor (s : TraceStates) (k : Nat) (owner : Owners) (i : Fin 16)
    (fd : Fin 32) : Prop :=
  let m := (s k).cpu.external
  let f := fdAddr lm i fd
  let n := (ramReadU16 m f).toNat
  let o := openFileAddr lm (n-1)
  let kind := (ramReadU32 m (o+4)).toNat
  let p := (ramReadU32 m (o+8)).toNat
  n ≠ 0 → n ≤ 128 ∧ ramReadU32 m o ≠ 0 ∧
    ((kind = 3 ∨ kind = 4) → PipeRight s k owner i (ramReadU32 m f) n kind p)

def Channels (s : TraceStates) (k : Nat) (owner : Owners) : Prop :=
  ∀ i fd, live lm (s k) i → Descriptor s k owner i fd

variable {s : TraceStates} {k n p kind : Nat} {owner : Owners} {i : Fin 16}
variable {word : UInt32}

theorem endpoint_cases {fd : Fin 32} (e : endpoint i.val fd.val = n) (nz : n ≠ 0) :
    (i = 0 ∧ (n = 1 ∨ n = 4)) ∨ (i = 1 ∧ (n = 5 ∨ n = 8)) ∨
    (i = 2 ∧ (n = 3 ∨ n = 2 ∨ n = 7 ∨ n = 6)) := by
  unfold endpoint at e
  split at e
  · exact .inl ⟨Fin.ext (by change i.val = 0; assumption), .inl e.symm⟩
  · exact .inl ⟨Fin.ext (by change i.val = 0; assumption), .inr e.symm⟩
  · exact .inr (.inl ⟨Fin.ext (by change i.val = 1; assumption), .inl e.symm⟩)
  · exact .inr (.inl ⟨Fin.ext (by change i.val = 1; assumption), .inr e.symm⟩)
  · exact .inr (.inr ⟨Fin.ext (by change i.val = 2; assumption), .inl e.symm⟩)
  · exact .inr (.inr ⟨Fin.ext (by change i.val = 2; assumption), .inr (.inl e.symm)⟩)
  · exact .inr (.inr ⟨Fin.ext (by change i.val = 2; assumption), .inr (.inr (.inl e.symm))⟩)
  · exact .inr (.inr ⟨Fin.ext (by change i.val = 2; assumption), .inr (.inr (.inr e.symm))⟩)
  · exact False.elim (nz e.symm)

theorem Channels.holder (h : Channels s k owner) (alive : live lm (s k) i)
    (held : holdsPipe lm (s k).cpu.external i p) :
    (bootPipe lm s k p ∧ (i = 0 → p < 2) ∧ (p < 2 → i = 0 ∨ i = 2)) ∨
    (¬ bootPipe lm s k p ∧ owner p = decide (i = 0)) := by
  obtain ⟨fd,nz,tag,obj⟩ := held
  subst p
  have kind' := (h i fd alive nz).2.2
  have pipe := kind' (by rcases tag with ht | ht <;> rw [ht] <;> decide)
  rcases pipe with ⟨boot,_,_,_,num,fd',src⟩ | later
  · have roles := endpoint_cases src nz
    refine .inl ⟨boot, ?_⟩
    rcases tag with ht | ht
    · rw [ht, show (3 : UInt32).toNat = 3 by decide] at num
      omega
    · rw [ht, show (4 : UInt32).toNat = 4 by decide] at num
      omega
  · exact .inr later

theorem Channels.topology (h : Channels s k owner) : pipeChannelTopology lm s k := by
  constructor
  · intro i p ne serviceLive alive serviceHeld held
    rcases h.holder serviceLive serviceHeld with ⟨boot,small,_⟩ | ⟨later,side⟩
    · rcases h.holder alive held with ⟨_,_,roles⟩ | ⟨other,_⟩
      · exact ⟨(roles (small rfl)).resolve_left ne, small rfl, boot⟩
      · exact False.elim (other boot)
    · rcases h.holder alive held with ⟨boot,_⟩ | ⟨_,other⟩
      · exact False.elim (later boot)
      · have eq := side.symm.trans other
        simp [ne] at eq
  · intro i fd alive
    dsimp only
    intro nz
    obtain ⟨bound,refs,right⟩ := h i fd alive nz
    refine ⟨bound, refs, fun tag boot => ?_⟩
    rcases right tag with ⟨_,facts⟩ | ⟨later,_⟩
    · exact facts
    · exact False.elim (later boot)

theorem fd_low (m : Ram) (a : Addr) :
    ramReadU16 m a = (ramReadU32 m a).toUInt16 := by
  apply UInt16.toBitVec_inj.mp
  simp only [ramReadU16, ramReadU32, UInt32.toBitVec_toUInt16,
    UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_ofNat, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat]
  bv_kernel

theorem boot_fd (h : initialTopology lm s k) (i : Fin 16) (fd : Fin 32) :
    let f := fdAddr lm i fd
    let n := endpoint i.val fd.val
    (ramReadU16 (s k).cpu.external f).toNat = n ∧
      (n ≠ 0 → ramReadU32 (s k).cpu.external f &&& 0x20000 = 0x20000) := by
  dsimp only
  rw [fd_low, h.2.2.2.1 i fd]
  unfold endpoint
  split <;> decide

theorem boot_used (h : initialTopology lm s k) (first : Kernel.Proofs.Checked.FirstUser s k)
    (small : p < 4) : bootPipe lm s k p := by
  refine ⟨small,k,Nat.le_refl _,first,?_⟩
  intro t lo hi
  rw [Nat.le_antisymm hi lo]
  exact (h.2.2.2.2.1 ⟨p,small⟩).1

theorem channels_start (h : initialTopology lm s k) (first : Kernel.Proofs.Checked.FirstUser s k)
    (unreplaced : ∀ i : Fin 16, i.val < 3 → notReplaced lm s k i) :
    Channels s k (fun _ => false) := by
  intro i fd _
  obtain ⟨num,flag⟩ := boot_fd h i fd
  unfold Descriptor
  dsimp only
  rw [num]
  intro nz
  let n := endpoint i.val fd.val
  have roles := endpoint_cases (i := i) (fd := fd) (n := n) rfl nz
  have small : i.val < 3 := by omega
  have originalRole := h.2.2.1 i
  rw [ite_eq_left small] at originalRole
  have bound : n - 1 < 8 := by omega
  obtain ⟨refs,tag,obj,_⟩ := h.2.2.2.2.2 ⟨n-1,bound⟩
  refine ⟨by change n ≤ 128; omega, ?_, ?_⟩
  · rw [refs]
    decide
  · rw [tag,obj]
    intro _
    have range : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    refine .inl ⟨boot_used h first ?_,originalRole.1,unreplaced i small,flag nz,?_,fd,rfl⟩
    · change ((n-1)/2).toUInt32.toNat < 4
      rcases range with e|e|e|e|e|e|e|e <;> rw [e] <;> decide
    · change n = 2 * ((n-1)/2).toUInt32.toNat + ((3+(n-1)%2).toUInt32.toNat-3) + 1
      rcases range with e|e|e|e|e|e|e|e <;> rw [e] <;> decide

end Kernel.Proofs.Direct.FsRun
