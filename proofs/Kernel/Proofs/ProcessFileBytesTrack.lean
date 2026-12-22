import Kernel.Proofs.ProcessFileBytesPool
import Kernel.Proofs.HighCertBootFrame

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy (KStack SCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def ByteTrack (w : InitialWorld) (C : Prop) (K : Addr → Prop) (P : Ram → Prop) :
    Nat → View → (View → Prop) → Prop
  | 0, x, Q => Q x
  | n+1, x, Q => P x.ram ∧ Track w C K 1 x (fun y => ByteTrack w C K P n y Q)

variable {w : InitialWorld} {C : Prop} {K L : Addr → Prop} {P : Ram → Prop}
    {n k : Nat} {x : View} {Q R : View → Prop} {d : Addr}

theorem ByteTrack.done (h : Q x) : ByteTrack w C K P 0 x Q := h

theorem ByteTrack.one (run : Track w C K 1 x Q) (src : P x.ram) :
    ByteTrack w C K P 1 x Q := ⟨src,run⟩

theorem ByteTrack.bind (h : ByteTrack w C K P n x Q)
    (next : ∀ y, Q y → ByteTrack w C K P k y R) : ByteTrack w C K P (n+k) x R := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; exact next _ h
  | succ n ih =>
    rw [Nat.succ_add]
    rw [ByteTrack] at h ⊢
    exact ⟨h.1,h.2.weaken fun _ stay => ih stay⟩

theorem ByteTrack.weaken (h : ByteTrack w C K P n x Q) (f : ∀ y, Q y → R y) :
    ByteTrack w C K P n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

private theorem journalFrame {z : Write}
    (safe : ∀ p v, (p,v) ∈ z.journal → ¬ L p) (m : Ram) : Frame L m (z.ram m) := by
  cases z with
  | none => exact .refl _
  | @store n a v =>
    intro p hp
    apply memStore_getElem?_of_ne
    intro j hj eq
    exact safe p (storedByte v j)
      ((BusMemory.entry_iff a p v _).mpr ⟨j,hj,eq,rfl⟩) hp

theorem ByteTrack.ofFrame (run : Track w C L n x Q) (sub : ∀ p, K p → L p)
    (holds : ∀ m, Frame L x.ram m → P m) : ByteTrack w C K P n x Q := by
  induction run with
  | done q => exact .done q
  | @issue n y _ pc op site ip guard safe tame _ ih =>
    rw [ByteTrack]
    refine ⟨holds _ (.refl _),.issue site ip guard
      (fun s p v mem hk => safe s p v mem (sub p hk)) tame fun s => .done ?_⟩
    exact ih s fun _ fr => holds _ ((journalFrame (safe s) _).trans fr)
  | @memory n y _ pc op site pub priv ip guard log safe tame _ ih =>
    rw [ByteTrack]
    refine ⟨holds _ (.refl _),.memory site pub priv ip guard log
      (fun s p v mem hk => safe s p v mem (sub p hk)) tame fun s => .done ?_⟩
    exact ih s fun _ fr => holds _ ((journalFrame (safe s) _).trans fr)

theorem ByteTrack.pool (run : Track w C (Retain K d k) n x Q)
    (holds : ∀ m, Frame (Outside d k) x.ram m → P m) : ByteTrack w C K P n x Q :=
  ByteTrack.ofFrame run (fun _ hp => .inl hp)
    (fun m fr => holds m (fr.mono fun _ hp => .inr hp))

theorem ByteTrack.stack (run : SCert n x Q) (away : ∀ p, K p → ¬ KStack p)
    (holds : ∀ m, Frame (fun p => ¬ KStack p) x.ram m → P m) : ByteTrack w C K P n x Q :=
  ByteTrack.ofFrame (HighCert.ATrackTP.ofStack (K := fun p => ¬ KStack p) run (fun _ hp => hp)) away holds

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
