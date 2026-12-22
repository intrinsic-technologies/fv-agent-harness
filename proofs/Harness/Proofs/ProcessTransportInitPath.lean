import Harness.Proofs.ProcessTransportInitOps
import Harness.Proofs.ProcessTransportCursorOpen
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s t u : Slot.CPU} {i j n : Nat} {vs : List Word}

theorem point (p : Fr s i n vs) : At s i := ⟨p.mapped,p.ready,p.wide,p.rip⟩

structure Leg (s t : Slot.CPU) : Prop where
  edge : ServiceStep s t
  site : CallbackSite s.RIP
  library : _root_.Harness.Spec.Headline.mbedCode s.RIP
  conn : t.RIP ≠ pcAt 0x2a3
  send : t.RIP ≠ pcAt 0x1630
  target : t.RIP = pcAt 0x82 ∨ 0x10001ebaa ≤ t.RIP.toNat

theorem Leg.make (p : Fr s i n vs) (next : t.RIP = pcAt j) (edge : ServiceStep s t)
    (site : CallbackSite (pcAt i) := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (target : pcAt j = pcAt 0x82 ∨ 0x10001ebaa ≤ (pcAt j).toNat := by decide)
    (inside : _root_.Harness.Spec.Headline.mbedPc (pcAt i) = true := by decide) : Leg s t :=
  ⟨edge,by rw [p.rip]; exact site,by rw [p.rip]; exact inside,by rw [next]; exact safe.1,by rw [next]; exact safe.2.1,
    by rw [next]; exact target⟩

inductive Steps : Slot.CPU → Slot.CPU → Prop where
  | one {a b : Slot.CPU} : Leg a b → Steps a b
  | cons {a b c : Slot.CPU} : Leg a b → Steps b c → Steps a c

theorem Steps.link {r : KernelRun} {k a b : Nat} {cfg : FilterConfig} {z : Socket}
    (path : Steps s t) (cut : Horizon r k b) (view : ViewAt r k b)
    (forms : ExecutesForms r b) (h : Linked r k a b cfg z s) :
    WireFromTls r b ∨ ∃ m, a < m ∧ Linked r k m b cfg z t ∧ NoSend r (k+a) (k+m) := by
  induction path generalizing a with
  | one e => exact h.helperStep cut view forms e.edge e.conn e.send e.site
  | cons e _ ih =>
    rcases h.helperStep cut view forms e.edge e.conn e.send e.site with done | ⟨m,lt,mid,q⟩
    · exact .inl done
    rcases ih mid with done | ⟨l,ml,last,p⟩
    · exact .inl done
    exact .inr ⟨l,Nat.lt_trans lt ml,last,q.join p⟩

variable {op : ToolsArgs.Instruction Slot.Mem}

theorem assign (p : Fr s i n vs) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice image op.off op.raw) (pre : op.pre s)
    (dest : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (other : d ≠ 4 := by decide) (off : op.off = i := by rfl)
    (bound : i < 0x26d6b := by decide) (kind : siteAccess i = .plain := by rfl)
    (size : siteLength i = op.raw.length := by rfl) (pos : 0 < op.raw.length := by decide)
    (source : CallbackSite (pcAt i) := by decide)
    (safe : SafeReturn (pcAt next) := by decide)
    (target : pcAt next = pcAt 0x82 ∨ 0x10001ebaa ≤ (pcAt next).toNat := by decide)
    (inside : _root_.Harness.Spec.Headline.mbedPc (pcAt i) = true := by decide) :
    ∃ t, Fr t next n vs ∧ Leg s t ∧ t.external = s.external ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [put] at m
  have ip := e.rip.trans dest
  have g : gpr t = setReg (gpr s) d v := by
    apply written
    · have w := e.writes; rw [put] at w; exact w
    · intro k ne
      exact e.agrees.agree (.reg k) (by
        cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl
  have sp : stackPtr t = stackPtr s := by
    change gpr t 4 = _
    rw [g,setReg,ite_eq_right (Ne.symm other)]
    rfl
  have atNext := (point p).start.next step r ip m
  refine ⟨t,⟨atNext.mapped,p.wide,r,ip,p.bank.same sp m⟩,.make p ip ?_ source safe target inside,m,g⟩
  exact ServiceStep.ofStep (point p) op pre pin step off bound
    (by rw [kind]; exact fun _ => True.intro) size pos
    (by rw [ip]; exact (safe.edge i).2.2)

theorem jump (p : Fr s i n vs) (pin : Slice image op.off op.raw) (pre : op.pre s)
    (dest : (op.effect s).rip = pcAt 0x82) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (bound : i < 0x26d6b := by decide)
    (kind : siteAccess i = .plain := by rfl) (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by decide) (source : CallbackSite (pcAt i) := by decide)
    (inside : _root_.Harness.Spec.Headline.mbedPc (pcAt i) = true := by decide) :
    ∃ t, Fr t 0x82 n vs ∧ Leg s t ∧ t.external = s.external ∧ gpr t = gpr s := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [put] at m
  have ip := e.rip.trans dest
  have g : gpr t = gpr s := funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl
  have atNext := (point p).start.next step r ip m
  refine ⟨t,⟨atNext.mapped,p.wide,r,ip,p.bank.same (congrFun g 4) m⟩,
    .make p ip ?_ source (by decide) (by decide) inside,m,g⟩
  exact ServiceStep.ofStep (point p) op pre pin step off bound
    (by rw [kind]; exact fun _ => True.intro) size pos
    (by rw [ip]; exact ((by decide : SafeReturn (pcAt 0x82)).edge i).2.2)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
