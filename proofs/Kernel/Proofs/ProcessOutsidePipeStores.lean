import Kernel.Proofs.VisitDescriptorFCerts
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open LoaderBoundary (Avoids)
open NetRun.DenialVisit (Widen)
open SlotModel.VisitDescriptor
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def extend (P : Addr → Prop) (p : Addr) : Prop := Widen P p ∨ FsRun.Metadata p

theorem store {P : Addr → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (Widen P) (Write.store a v).journal) (bound : a.toNat + n/8 ≤ 2^64)
    (apart : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids (extend P) (Write.store a v).journal := by
  have miss : Avoids FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ bound
    intro p hp hm
    unfold Window at hp
    unfold FsRun.Metadata Window at hm
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (miss.2 p b mem)⟩

abbrev Release (U : Fin 4 → Prop) :=
  extend (fun p => SlotModel.FsRecovery.Close.ReleaseP U p ∨ Window 0x62a9c0 22 p)
abbrev All := Release (fun _ => True)

theorem allOf {U : Fin 4 → Prop} {p : Addr} (h : Release U p) : All p :=
  h.elim (fun hp => .inl (PF.ReleaseAll.of hp)) Or.inr

theorem ofJournal {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Registry.PC.Avoid.OtherCert (extend (fun p =>
        Registry.PC.Journal.kept p ∨ Window 0x62a9c0 22 p)) n x Q) :
    Registry.PC.Avoid.OtherCert (Release U) n x Q := by
  apply h.mono
  rintro p (((r | f) | pas) | inode)
  · exact .inl (.inl (.inl (SlotModel.FsRecovery.Close.ReleaseP.kept r)))
  · exact .inl (.inl (.inr f))
  · exact .inl (.inr pas)
  exact .inr inode

theorem descriptor {a : Addr} {n : Nat} {v : BitVec n} (i : Fin 16)
    (lo : 0x20d210 + 912 * i.val + 776 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912 * i.val + 904) :
    Avoids All (Write.store a v).journal := by
  have := i.isLt
  exact store (PF.avoid_fdArea i lo hi) (by omega) (.inl (by omega))

theorem file {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960) :
    Avoids All (Write.store a v).journal :=
  store (PF.avoid_fileArea lo hi) (by omega) (.inl (by omega))

theorem header {q : Nat} {U : Fin 4 → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (hq : q < 16)
    (lo : 0x212960 + 0x1018*q ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960 + 0x1018*q + 20)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Avoids (Release U) (Write.store a v).journal :=
  store (PF.avoid_pipeRow hq lo hi out) (by omega) (.inl (by omega))

theorem high {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x62a9e2 ≤ a.toNat ∧ a.toNat + n/8 ≤ 2^64) = true) :
    Avoids All (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  exact store (PF.avoid_high mac flag check) hi (.inr (by omega))

end Kernel.Proofs.Direct.ProcessOutside.Pipe

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.OutsidePipe [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Pipe.extend,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.ReleaseAll.of =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.allOf,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.ReleaseP.ofJournal =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.ofJournal,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.avoid_fdArea =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.descriptor,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.avoid_fileArea =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.file,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.avoid_pipeRow =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.header,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.avoid_high =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.high
] in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.frontA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.flagsBad
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.scansA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.callA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.installsA
