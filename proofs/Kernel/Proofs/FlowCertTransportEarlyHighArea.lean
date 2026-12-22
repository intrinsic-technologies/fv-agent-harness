import Kernel.Proofs.FlowCertTransportEarlyHighRule
import Kernel.Proofs.FlowCertTransportEarlyColdPrepare

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs RoleLoader
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 650000

def Local.Kernel.Proofs.Direct.Workspace.cold (p : Addr) : Prop :=
  Workspace p ∧ 0x62a9dc ≤ p.toNat

def Local.Kernel.Proofs.Direct.ProcRecovery.Cold.allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Inside Local.Kernel.Proofs.Direct.Workspace.cold a (n / 8)

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.safe {d : Write}
    (h : Local.Kernel.Proofs.Direct.ProcRecovery.Cold.allowed d) : Journal d.journal := by
  cases d with
  | none => exact .nil
  | @store n a v =>
    change Inside Local.Kernel.Proofs.Direct.Workspace.cold a (n/8) at h
    apply Journal.offCounters
    intro p b mem
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    exact .inr (h.byte i hi).2

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound {a : Addr} {n : Nat}
    (h : Inside Workspace a n) (l : 0x62a9dc ≤ a.toNat) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold a n :=
  ⟨h.1,h.2.1,fun p lo hi => ⟨h.2.2 p lo hi,Nat.le_trans l lo⟩⟩

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.ProcRecovery.Load.Caller.stackArea {i : Fin 16} {s src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) (k len : Nat)
    (small : k ≤ 256) (fit : len ≤ k+16) : Inside Local.Kernel.Proofs.Direct.Workspace.cold (s-bump k) len := by
  have := h.low
  have := h.below k small
  exact Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound (h.stackArea k len small fit) (by omega)

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.RoleLoader.Scratch.safe {s : Addr} (h : Scratch s) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold s 40 := Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound h.safe (by have := h.lo; omega)

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.RoleLoader.Scratch.pair {s : Addr} (h : Scratch s) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold s 16 := Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound h.pair (by have := h.lo; omega)

variable {s ret src off info ph size : Addr} {n : Nat} {x : View}

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.ProcRecovery.Validate.Caller.localArea (h : Direct.ProcRecovery.Validate.Caller s ret src info x) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold s 160 := Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound h.localArea (by have := h.low; omega)

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.ProcRecovery.Table.Stack.store (h : Direct.ProcRecovery.Table.Stack s x) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold (s+24) 8 := by
  have := h.high
  have := h.low
  exact Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound h.store (by have pos : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega); omega)

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.ProcRecovery.Source.Caller.push (h : Direct.ProcRecovery.Source.Caller s src off n x) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold (s-8) 8 := by
  have := h.low
  have e : (s-8).toNat = s.toNat-8 := h.below 8 (by decide)
  exact Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound h.push (by omega)

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.Area.ProcRecovery.Check.Caller.saved (h : Direct.ProcRecovery.Check.Caller s ph size x) :
    Inside Local.Kernel.Proofs.Direct.Workspace.cold s 8 := Local.Kernel.Proofs.Direct.ProcRecovery.Cold.bound h.saved (by have := h.low; omega)

end Kernel.Proofs.Direct.NetRun.Early
