import Kernel.Proofs.PrepQuietRead
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes Records Metadata SameChannels)
open Kernel.Proofs.Direct.PrepCopy.Pipe (FixedRows headAddr head_nat)
local notation "lm" => KernelLinkMap.pinned

variable {x z : View} {s ret v len : Addr} {i p : Fin 16} {j : Fin 128}
  {n : Nat} {w : InitialWorld}

theorem Stopped.records (r : Stopped s ret v x z) (st : Stack s) :
    Frame Records x.ram z.ram := by
  refine r.frame.mono ?_
  intro a ha
  exact (st.low 0 (by have := ha.2; omega)).1

theorem offset_disjoint (j : Fin 128) {a : Addr} (ha : TableBytes a) :
    ¬ Window (openFileAddr lm j.val + 16).toNat 8 a := by
  have addr := Direct.FsRecovery.reference_nat j.isLt
  have field : (openFileAddr lm j.val+16).toNat =
      (openFileAddr lm j.val).toNat+16 := addr_sum _ 16 (by omega)
  unfold Window
  rcases ha with (hp|hp) | ⟨i,hp⟩ | ⟨q,hp⟩ | ⟨p,hp⟩
  · unfold Window at hp; omega
  · omega
  · unfold Window at hp; omega
  · unfold Window at hp
    by_cases eq : j.val = q.val <;> omega
  · unfold Window at hp; omega

theorem Advanced.fields (r : Advanced i j s ret len x z) (st : Stack s) :
    Frame TableBytes x.ram z.ram := by
  refine r.frame.mono ?_
  intro a ha
  have lt := ha.records.2
  exact ⟨st.low i (by omega),offset_disjoint j ha⟩

theorem Piped.rows (r : Piped i p s ret n x z) (st : Stack s) :
    FixedRows p x.ram z.ram := by
  refine r.frame.mono ?_
  intro a ha
  have lt := ha.1.2
  refine ⟨st.low i (by omega),?_⟩
  have outsideRow := ha.2
  unfold Window at outsideRow ⊢
  omega

theorem Piped.metadata (r : Piped i p s ret n x z) (st : Stack s) :
    Frame Metadata x.ram z.ram := by
  refine r.frame.mono ?_
  intro a ha
  have bound := head_nat p
  have lt : Records a := TableBytes.records (.inl ha)
  refine ⟨st.low i (by have := lt.2; omega),?_⟩
  unfold Metadata Window at ha
  unfold Window
  omega

theorem Piped.progress (r : Piped i p s ret n x z) (enough : n ≤ available x.ram p) :
    (PrepCopy.Pipe.head z.ram p).toNat =
      ((PrepCopy.Pipe.head x.ram p).toNat + n)%4096 ∧
    available z.ram p = available x.ram p - n := by
  unfold available at enough ⊢
  have hi := (PrepCopy.Pipe.count x.ram p).isLt
  have num : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [r.head,r.count]
  constructor
  · have e := congrArg BitVec.toNat (PrepCopy.Pipe.mask (PrepCopy.Pipe.head x.ram p) n)
    rw [BitVec.toNat_setWidth,bump,addr_nat (by omega)] at e
    change (PrepCopy.Pipe.newHead p n x.ram).toNat % 2^64 = _ at e
    rw [Nat.mod_eq_of_lt (by have := (PrepCopy.Pipe.newHead p n x.ram).isLt; omega)] at e
    exact e
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [num]; exact enough)),num]

theorem Piped.tables (r : Piped i p s ret (amount x p) x z) (st : Stack s)
    (fs : RuntimeTables w x.ram) (keep : ∀ a, (peek x.ram a).isSome → (peek z.ram a).isSome) :
    RuntimeTables w z.ram := by
  have fixed := r.rows st
  have md := r.metadata st
  have tables := fixed.tables fs.files keep (by
    intro used
    have hi : available x.ram p ≤ 4096 := (PrepCopy.Pipe.header_bounds fs.files used).2
    have prog := r.progress (Nat.min_le_left _ _)
    change _ ∧ available z.ram p ≤ 4096
    rw [prog.1,prog.2]
    omega)
  exact ⟨fs.boot.tables md tables,fs.dir.metadata md,tables,fixed.balanced fs.balanced,
    fixed.ends fs.ends⟩

theorem Post.tables (r : Post i s ret x z) (st : Stack s) (fs : RuntimeTables w x.ram) :
    RuntimeTables w z.ram := by
  cases r.effect with
  | stopped a => exact fs.frame (a.records st)
  | regular _ _ _ a => exact fs.fields (a.fields st) (fun p _ _ => r.keep p)
  | pipe _ _ _ _ a => exact a.tables st fs r.keep

theorem Post.channels (r : Post i s ret x z) (st : Stack s) : SameChannels x.ram z.ram := by
  cases r.effect with
  | stopped a => exact TableBytes.channels ((a.records st).mono fun _ => TableBytes.records)
  | regular _ _ _ a => exact TableBytes.channels (a.fields st)
  | pipe _ _ _ _ a => exact (a.rows st).same

end Kernel.Proofs.Direct.SlotModel.SysRead
