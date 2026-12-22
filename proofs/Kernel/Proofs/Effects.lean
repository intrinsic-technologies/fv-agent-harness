import Kernel.Proofs.Access
import Kernel.Proofs.Rules
import Kernel.Proofs.Boundary
import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure View where
  pc : Addr
  regs : Runtime.Array 32 Addr
  flags : Addr
  ram : Ram

def view (b : PlatformState) : View :=
  ⟨b.cpu.RIP, b.cpu.GPR, b.cpu.RFLAGS, b.cpu.external⟩

def project (s : BusCpu) : View := ⟨s.RIP,s.GPR,s.RFLAGS,s.external.ram⟩

def View.reg (x : View) (r : BitVec 5) : Addr := x.regs[gprIndex r]
def View.sp (x : View) : Addr := x.reg 4

inductive Write where
  | none
  | store {n : Nat} (a : Addr) (v : BitVec n)

namespace Write

def bus (d : Write) (m : Uart.Bus) : Uart.Bus :=
  match d with
  | .none => m
  | .store a v => memStore m a v

def ram (d : Write) (m : Ram) : Ram :=
  match d with
  | .none => m
  | .store a v => memStore m a v

def journal : Write → List (Addr × UInt8)
  | .none => []
  | .store a v => BusMemory.entries a v

def allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Inside Workspace a (n / 8)

theorem projection (d : Write) (m : Uart.Bus) : (d.bus m).ram = d.ram m.ram := by
  cases d
  · rfl
  · exact bus_store_ram _ _ _

theorem keep {d : Write} (h : d.allowed) (m : Ram) :
    Frame (fun p => ¬ Workspace p) m (d.ram m) := by
  cases d with
  | none => exact fun _ _ => rfl
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact fun p hp => memStore_getElem?_of_ne m a v p (fun i hi he => hp (he ▸ h.byte i hi))

theorem present (d : Write) {m : Ram} (h : Present m) : Present (d.ram m) := by
  cases d with
  | none => exact h
  | store a v => exact fun p hp => memStore_isSome m a v p (h p hp)

theorem log {d : Write} (h : d.allowed) (m : Uart.Bus) :
    (d.bus m).storesRev = d.journal.reverse ++ m.storesRev ∧
    (d.bus m).writesRev = m.writesRev := by
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact BusMemory.exact_log _ _ _ h.1

theorem dest {d : Write} (h : d.allowed) {p : Addr} {b : UInt8} (hx : (p,b) ∈ d.journal) :
    Workspace p := by
  cases d with
  | none => cases hx
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hx
    exact h.byte i hi
end Write

structure Effect where
  pc : Addr
  regs : Runtime.Array 32 Addr
  flags : Addr
  write : Write := .none

def Effect.apply (d : Effect) (x : View) : View :=
  ⟨d.pc,d.regs,d.flags,d.write.ram x.ram⟩

theorem view_raise (x : Option AsyncSignal) (b : PlatformState) :
    view (raiseSignal x b) = view b := by
  rcases x with _ | (_ | v) <;> rfl

abbrev Events := List (String × String)

def NoPort (old new : Events) : Prop :=
  ∃ kinds : List String, new = kinds.map (fun k => ("isa.memory",k)) ++ old

theorem NoPort.same {xs : Events} : NoPort xs xs := ⟨[],rfl⟩

theorem NoPort.memory {xs : Events} (kind : String) : NoPort xs (("isa.memory",kind)::xs) :=
  ⟨[kind],rfl⟩

theorem NoPort.rmw {xs : Events} :
    NoPort xs (("isa.memory","store")::("isa.memory","load")::xs) := ⟨["store","load"],rfl⟩

theorem NoPort.empty {old new : Events} (h : NoPort old new) :
    extractNewPortReads old.length new = [] ∧ extractNewPortWrites old.length new = [] := by
  obtain ⟨k,rfl⟩ := h
  have take : ((k.map fun x => ("isa.memory",x)) ++ old).take k.length =
      k.map fun x => ("isa.memory",x) := by
    simp
  simp only [extractNewPortReads,extractNewPortWrites,extractNewPortEvents,
    List.length_append,List.length_map,Nat.add_sub_cancel,take,← List.map_reverse]
  generalize k.reverse = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ih

structure Realizes (s t : BusCpu) (d : Effect) : Prop where
  fixed : fixedPart t = fixedPart s
  pc : t.RIP = d.pc
  regs : t.GPR = d.regs
  flags : t.RFLAGS = d.flags
  bus : t.external = d.write.bus s.external
  port : NoPort s.traceEventsRev t.traceEventsRev

end Kernel.Proofs.Direct
