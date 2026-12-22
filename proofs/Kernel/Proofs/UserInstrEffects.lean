import Kernel.Proofs.UserAccessStores
import Kernel.Proofs.UserInstrRegister

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open UserAccess (Stores Confined storeBytes)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure MemEffect where
  oracle : Runtime.Oracle
  events : List String
  stores : Stores

namespace MemEffect

def apply (e : MemEffect) (s : BusCpu) : BusCpu :=
  { s with oracle := e.oracle
           traceEventsRev := e.events.map (fun k => ("isa.memory",k)) ++ s.traceEventsRev
           external := storeBytes e.stores s.external }

def result (e : MemEffect) (u : Regs) (keep : Bool) (s : BusCpu) : BusCpu :=
  { u.apply (e.apply s) with
    Repeat_String_Operation := if keep then s.Repeat_String_Operation else false }

theorem completed (e : MemEffect) (u : Regs) (keep : Bool) (s : BusCpu) :
    finishDecoded keep (u.apply (e.apply s)) = e.result u keep s := by
  cases keep <;> rfl

private theorem ports {α : Type} (ch : String) (mk : UInt16 → Nat → UInt32 → α)
    (ne : ("isa.memory" == ch) = false) (prev : Nat) (xs : List (String × String))
    (events : List String) :
    extractNewPortEvents ch mk prev (events.map (fun k => ("isa.memory",k)) ++ xs) =
    extractNewPortEvents ch mk prev xs := by
  induction events with
  | nil => rfl
  | cons x l ih =>
    exact (UserFault.memory_ports ch mk ne prev
      (l.map (fun k => ("isa.memory",k)) ++ xs) x 1).trans ih

private theorem backing (ops : Stores) (b : Uart.Bus) (p : Addr) (h : (peek b.ram p).isSome) :
    (peek (storeBytes ops b).ram p).isSome := by
  induction ops generalizing b with
  | nil => exact h
  | cons x xs ih => exact ih _ (bus_grows b x.1 x.2 p h)

variable {i : Fin 16} {s : BusCpu}

theorem post (e : MemEffect) (u : Regs) (keep : Bool) (h : FullReady s)
    (safe : SafeFlags s.RFLAGS u.flags) (confined : Confined i e.stores) :
    Post i (ramCpu s) (e.result u keep s) := by
  have old := h.ready.post (i := i) 0
  have logs := confined.logs s.external
  refine ⟨old.system,safe.masked,.inl h.ready.user,?_,?_,?_,logs.1.trans h.ready.uart,?_⟩
  · exact (confined.frame s.external).mono (fun _ hp slot => hp (.inl slot))
  · exact (ports "platform.io_read" PortReadEvent.mk (by decide) s.traceEventsRev.length s.traceEventsRev e.events).trans old.reads
  · exact (ports "platform.io_write" PortWriteEvent.mk (by decide) s.traceEventsRev.length s.traceEventsRev e.events).trans old.writes
  · intro x hx
    change x ∈ (storeBytes e.stores s.external).storesRev at hx
    rw [logs.2.2,h.ready.stores,List.append_nil,List.mem_reverse] at hx
    exact .inl (confined x hx)

theorem controls (e : MemEffect) (u : Regs) (keep : Bool) (s : BusCpu) :
    Controls s (e.result u keep s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,backing e.stores s.external,id⟩

theorem continued (e : MemEffect) (u : Regs) (keep : Bool) (h : FullReady s)
    (safe : SafeFlags s.RFLAGS u.flags) : Continued s (e.result u keep s) := by
  refine ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,fun _ =>
    ⟨h.fields.ss,h.fields.stack,h.fields.descriptor,h.fields.high,safe.iopl.trans h.fields.iopl,
      safe.vm.trans h.fields.vm,h.fields.sti,h.fields.concurrent⟩,?_,?_⟩
  · intro bad
    have eq : (3 : Int) = 0 := h.ready.user.symm.trans bad
    contradiction
  · exact ⟨id,id,fun f => f.transfer rfl,fun _ => id,id,id,id,id,
      fun a => a.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩

theorem replay (e : MemEffect) (u : Regs) (keep : Bool) (confined : Confined i e.stores)
    (s : BusCpu) (st : UInt8) (m : Ram) (es : List (String × String)) :
    ReplayWith es (e.result u keep s) (e.result u keep (perturb s st m es)) s.external.ram m := by
  have rep := confined.replay s st m es
  exact ⟨(List.append_assoc _ _ _).symm,rfl,rep.uart,rep.stores,rep.bytes⟩

theorem success (e : MemEffect) (u : Regs) (keep : Bool) (h : FullReady s)
    (lma : s.IA32_EFER.LMA = 1) (safe : SafeFlags s.RFLAGS u.flags)
    (confined : Confined i e.stores) (resume : ResumeOK s (e.result u keep s)) :
    FullExit i s (.ok ()) (e.result u keep s) := by
  have code := h.ready.codeOK 0
  refine ⟨⟨.ok (e.post u keep h safe confined) (in64BitMode_of_flatCode64 h.ready.flat lma) ?_
    (fun _ => ⟨rfl,code.flat,code.stack,code.code,code.data⟩) (e.controls u keep s),
    fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,fun _ => e.continued u keep h safe,
    fun _ _ => resume⟩
  intro bad
  have eq : (3 : Int) = 0 := h.ready.user.symm.trans bad
  contradiction

theorem exception (e : MemEffect) (u : Regs) (h : FullReady s)
    (safe : SafeFlags s.RFLAGS u.flags) (confined : Confined i e.stores)
    (info : Exception_Info) (hw : UserFault.Hardware info.vector) (ne : info.vector ≠ 1) :
    FullExit i s (.error (.raised (.Exception_Info info))) (e.result u true s) := by
  have code := h.ready.codeOK 0
  exact ⟨⟨.fault info hw (fun bad => (ne bad).elim) h.ready.active h.ready.stack h.ready.descriptor
    (e.post u true h safe confined) h.ready.user ⟨rfl,code.flat,code.stack,code.code,code.data⟩
    h.ready.concurrent (e.controls u true s),fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,
    fun _ => e.continued u true h safe,fun bad => by contradiction⟩

end MemEffect
end Kernel.Proofs.Direct.UserInstr
