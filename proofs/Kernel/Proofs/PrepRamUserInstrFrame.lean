import Kernel.Proofs.UserAccessRead
import Kernel.Proofs.UserAccessWrite
import Kernel.Proofs.UserInstrRegister
import Kernel.Proofs.Effects

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Change where
  regs : Runtime.Array 32 Addr
  flags : Addr
  again : Bool
  oracle : Runtime.Oracle
  events : List String
  ops : Stores

def record (s : BusCpu) (events : List String) (ops : Stores) : Change :=
  ⟨s.GPR,s.RFLAGS,s.Repeat_String_Operation,s.oracle,events,ops⟩

def Change.apply (d : Change) (s : BusCpu) : BusCpu :=
  { s with
    GPR := d.regs, RFLAGS := d.flags, Repeat_String_Operation := d.again,
    oracle := d.oracle, traceEventsRev := d.events.map (fun k => ("isa.memory",k)) ++ s.traceEventsRev,
    external := storeBytes d.ops s.external}

def Change.atNext (d : Change) (s : BusCpu) (next : Addr) : BusCpu :=
  d.apply {s with Next_IP := next}

structure Sound (i : Fin 16) (s : BusCpu) (r : Result Unit) (d : Change) : Prop where
  allowed : ∀ e, r = .error e → DataFault e
  flags : SafeFlags s.RFLAGS d.flags
  stores : Confined i d.ops

def Iteration (i : Fin 16) (s : BusCpu) (act : Walk.Action Unit) : Prop :=
  ∃ r d, Sound i s r d ∧ ∀ z, Prefix.Variant i s z → act.run z = (r,d.apply z)

variable {i : Fin 16} {s z : BusCpu} {d : Change} {r : Result Unit}

theorem unchanged (s : BusCpu) (i : Fin 16) :
    Sound i s (.ok ()) (record s [] []) :=
  ⟨(fun _ h => nomatch h), .refl _,fun _ hx => (List.not_mem_nil hx).elim⟩

theorem grows (ops : Stores) (b : Uart.Bus) (p : Addr) (h : (peek b.ram p).isSome) :
    (peek (storeBytes ops b).ram p).isSome := by
  induction ops generalizing b with
  | nil => exact h
  | cons x xs ih => exact ih _ (bus_grows b x.1 x.2 p h)

theorem Sound.variant (h : Sound i s r d) (v : Prefix.Variant i s z) : Sound i z r d := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact ⟨h.allowed,h.flags,h.stores⟩

theorem Sound.post (h : Sound i s r d) (hs : Ready s) (next : Addr) :
    Post i (ramCpu s) (d.atNext s next) := by
  have log := h.stores.logs s.external
  have port : NoPort s.traceEventsRev (d.atNext s next).traceEventsRev := ⟨d.events,rfl⟩
  refine ⟨(hs.post (i := i) 0).system,h.flags.masked,.inl hs.user,
    fun p hp => h.stores.frame s.external p (fun mem => hp (.inl mem)),
    port.empty.1,port.empty.2,log.1.trans hs.uart,?_⟩
  change ∀ x ∈ (storeBytes d.ops s.external).storesRev, _
  rw [log.2.2,hs.stores,List.append_nil]
  exact fun x hx => .inl (h.stores x (List.mem_reverse.mp hx))

theorem Change.controls (d : Change) (s : BusCpu) (next : Addr) : Controls s (d.atNext s next) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,grows d.ops s.external,id⟩

theorem Sound.replay (h : Sound i s r d) (st : UInt8) (m : Ram) (es : Events) (next : Addr) :
    ReplayWith es (d.atNext s next) (d.atNext (perturb s st m es) next) s.external.ram m := by
  have rep := h.stores.replay s st m es
  exact ⟨(List.append_assoc _ _ _).symm,rfl,rep.uart,rep.stores,rep.bytes⟩

theorem Sound.exit (h : Sound i s r d) (hs : Ready s) (lma : s.IA32_EFER.LMA = 1) (next : Addr) :
    StrongExit i s r (d.atNext s next) := by
  have code := hs.codeOK 0
  have cs : CodeOK s (d.atNext s next) := ⟨rfl,code.flat,code.stack,code.code,code.data⟩
  refine ⟨?_,fun _ _ => ⟨hs.code.code,hs.code.data⟩⟩
  cases r with
  | ok _ =>
    refine .ok (h.post hs next) (in64BitMode_of_flatCode64 hs.flat lma) ?_ (fun _ => cs) (d.controls s next)
    intro eq
    change s.CPL = 0 at eq
    rw [hs.user] at eq
    contradiction
  | error e =>
    obtain ⟨info,rfl,hv,ne⟩ := (h.allowed e rfl).hardware
    exact .fault info hv (fun eq => (ne eq).elim) hs.active hs.stack hs.descriptor
      (h.post hs next) hs.user cs hs.concurrent (d.controls s next)

end Kernel.Proofs.Direct.UserInstr.Strings
