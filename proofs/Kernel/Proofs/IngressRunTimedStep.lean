import Kernel.Proofs.IngressRunTimedCall
import Kernel.Proofs.IngressRunCursor

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open RunIngress (Aligned)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {D : Addr → Prop} {pc : Addr} {ps : List Addr} {v : View} {Q : View → Prop}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {x y l r : PlatformState}
  {i : Nat} {o : StepObs} {op : Form}

theorem Leaf.uncons (h : Leaf D (pc :: ps) v Q) (w : InitialWorld) :
    ∃ op : Form, SlotModel.HighCert.Origin D readOnly v pc op ∧ Stamp pc op ∧
      HighCert.PublicAt w D v op ∧ v.pc = pc ∧ op.guard v ∧
      (∀ q, (op.eval v q).write = .none) ∧ ∀ q, Leaf D ps ((op.eval v q).apply v) Q := by
  cases h with
  | issue site ip guard nw cont =>
    have origin : SlotModel.HighCert.Origin D readOnly v pc _ := .direct site.base
    exact ⟨_,origin,site.stamp,(HighCert.Public.direct site.base.stable).atView origin.stable,
      ip,guard,nw,cont⟩
  | read site ip src ea cont =>
    have origin : SlotModel.HighCert.Origin D readOnly v pc _ :=
      .memory (site.base.site src) (fun _ _ _ mem _ => False.elim (List.not_mem_nil mem))
    refine ⟨_,origin,site.stamp _,HighCert.Public.atView (fetch_key _ _ _ _ _ _) origin.stable,ip,
      ⟨ea,src.low.bounds,src.low.present⟩,fun _ => rfl,fun _ => ?_⟩
    rw [← ip] at cont
    exact cont

structure Booked (pc : Addr) (x l : PlatformState) : Prop where
  recordEq : ∃ f, residue l.cpu =
    record (profile pc).1 (profile pc).2.use f {x.cpu with external := ()}
  flags : clearStatusFlags l.cpu.RFLAGS = clearStatusFlags x.cpu.RFLAGS

theorem Booked.aligned (left : Booked pc x l) (right : Booked pc y r) (h : Aligned x y) :
    Aligned l r := by
  obtain ⟨f,hf⟩ := left.recordEq
  obtain ⟨g,hg⟩ := right.recordEq
  exact h.recorded (n := (profile pc).1) (cost := (profile pc).2) hf hg left.flags right.flags

variable [Kernel.Proofs.NetworkConfig]

theorem Stamp.retired (stamp : Stamp pc op) (site : SlotModel.HighCert.Origin D readOnly v pc op)
    (ready : SlotModel.HighCert.Ready w e x) (clear : ¬ Resume.Pending x)
    (ip : v.pc = pc) (mt : HighCert.Matches D v (view x)) (g : op.guard v)
    (edge : Kernel.Proofs.Checked.Platform.step e x = .next l o) : Booked pc x l := by
  letI : Bindings := bindAt e x
  obtain ⟨_,_,t,bus,eq,raw⟩ := site.checked x.tsc rfl (input e x)
    (ready.cpuInput clear) ready.aperture ready.vmx ip mt g
  have cpu : l.cpu = {t with external := l.cpu.external} := by
    have hb : BusStep e x t := bus
    obtain ⟨hl,_⟩ := PlatformStepResult.next.inj (hb.retire.symm.trans edge)
    subst l
    rfl
  have book : residue l.cpu = residue t := congrArg residue cpu
  have fl : l.cpu.RFLAGS = t.RFLAGS := congrArg (·.RFLAGS) cpu
  have flags : x.cpu.RFLAGS = v.flags := mt.flags
  obtain ⟨f,cost⟩ := stamp.book
  rw [cost] at eq
  refine ⟨⟨f,book.trans eq⟩,?_⟩
  rw [fl,raw.flags,stamp.keep,flags]

theorem Stamp.witness (stamp : Stamp pc op)
    (wit : SlotModel.HighCert.Witness D readOnly w e sig i x l o v pc op) :
    Booked pc (raiseSignal (sig i) x) l := by
  have mt : HighCert.Matches D v (view (raiseSignal (sig i) x)) := by
    rw [view_raise]; exact wit.same
  obtain ⟨_,_,svc⟩ := wit.bus
  exact stamp.retired wit.site (wit.ready.raise (sig i)) wit.clear wit.ip mt wit.guard svc.exactStep

end Kernel.Proofs.Direct.IngressFilter.Timed
