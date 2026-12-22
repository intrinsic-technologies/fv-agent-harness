import Kernel.Proofs.RunServiceCommandAt
import Kernel.Proofs.RunServiceStable
import Kernel.Proofs.EgressRunTxTransport

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {cfg : Ena.Config} {m n : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}
  {d z : Ena.Device} {cmd : ByteArray} {head tail : Nat}

def RxId (d : Ena.Device) : Prop := ∀ q, d.rx = some q → q.cqId = 1

structure CommandEffect (d z : Ena.Device) : Prop where
  queue : z.rx = d.rx
  pool : z.ctrl.rxPool = d.ctrl.rxPool
  pending : z.ctrl.pendingRx = d.ctrl.pendingRx
  backlog : z.ctrl.rxBacklog = d.ctrl.rxBacklog
  enabled : Enabled d → Enabled z
  read : z.ctrl.readRequest = d.ctrl.readRequest
  door : z.ctrl.adminTail = d.ctrl.adminTail
  tx : EgressRun.TxProgrammed d → EgressRun.TxProgrammed z

namespace CommandEffect

theorem refl (d : Ena.Device) : CommandEffect d d :=
  ⟨rfl,rfl,rfl,rfl,id,rfl,rfl,id⟩

private theorem sq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dir : field cmd 6 1 = 32) :
    CommandEffect s.nic (destroySq s cmd).1.nic := by
  simp only [destroySq,Id.run,pure,dir,show (32 / 32 == 1) = true by decide,
    ite_true]
  split
  · exact .refl _
  split
  · rename_i q hq
    split
    · exact .refl _
    refine ⟨rfl,rfl,rfl,rfl,id,rfl,rfl,?_⟩
    intro prev
    refine ⟨?_,prev.latch,fun _ => rfl⟩
    intro r eq
    obtain rfl := Option.some.inj (show some {q with sqBase := none} = some r from eq)
    exact prev.queue q hq
  · exact .refl _

private theorem cq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (idx : field cmd 4 2 = 0) (ids : RxId s.nic) :
    CommandEffect s.nic (destroyCq s cmd).1.nic := by
  simp only [destroyCq,idx,Id.run,pure]
  split
  rename_i q hx
  split
  · split
    · refine ⟨rfl,rfl,rfl,rfl,id,rfl,rfl,?_⟩
      intro prev
      refine ⟨?_,prev.latch,fun _ => rfl⟩
      intro r eq
      change some {q with cqLive := false} = some r at eq
      cases Option.some.inj eq
      exact prev.queue q hx
    · refine ⟨rfl,rfl,rfl,rfl,id,rfl,rfl,?_⟩
      intro prev
      refine ⟨?_,prev.latch,prev.stopped⟩
      intro r eq
      change none = some r at eq
      contradiction
  all_goals
    split
    rename_i q hq
    split
    · rename_i live
      rw [ids q hq] at live
      contradiction
  all_goals
    split
    · exact ⟨rfl,rfl,rfl,rfl,id,rfl,rfl,fun prev => ⟨prev.queue,prev.latch,prev.stopped⟩⟩
    · exact .refl _

theorem command (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) (legal : Allowed cmd) (ids : RxId s.nic) :
    CommandEffect s.nic (adminCommand s cmd out).1.nic ∧ (adminCommand s cmd out).1.ram = s.ram := by
  rcases legal with ⟨op,_⟩ | ⟨op,dir⟩ | ⟨op,idx⟩
  · simp only [adminCommand,op]
    repeat' split
    all_goals
      refine ⟨⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,fun prev => ⟨prev.queue,prev.latch,prev.stopped⟩⟩,rfl⟩
      first | exact id | exact fun en => ⟨en.1,rfl⟩
  · simp only [adminCommand,op]
    refine ⟨sq s dir,?_⟩
    simp only [destroySq,Id.run,pure]
    repeat' split
    all_goals rfl
  · simp only [adminCommand,op]
    refine ⟨cq s idx ids,?_⟩
    simp only [destroyCq,Id.run,pure]
    repeat' split
    all_goals rfl

private theorem scalar (h : CommandEffect d s.nic) (a n v : Nat) :
    CommandEffect d (putField s a n v).nic := by
  rw [field_nic]
  exact h

private theorem failed (h : CommandEffect d s.nic) :
    CommandEffect d (withCtrl s {s.nic.ctrl with failed := true}).nic :=
  ⟨h.queue,h.pool,h.pending,h.backlog,h.enabled,h.read,h.door,
    fun x => ⟨(h.tx x).queue,(h.tx x).latch,(h.tx x).stopped⟩⟩

private theorem bump (h : CommandEffect d s.nic) (v : Nat) :
    CommandEffect d {s.nic with adminHead := v} :=
  ⟨h.queue,h.pool,h.pending,h.backlog,h.enabled,h.read,h.door,
    fun x => ⟨(h.tx x).queue,(h.tx x).latch,(h.tx x).stopped⟩⟩

private theorem branch {p : Prop} [Decidable p] (a : CommandEffect d s.nic)
    (b : CommandEffect d t.nic) : CommandEffect d (if p then s else t).nic := by
  split <;> assumption

theorem one (i : Ena.Input) (ids : RxId s.nic) (request : CommandAt s.nic.adminHead s.ram tail)
    (run : adminOne i enaAqBase enaAcqBase 32 32 s = some t) : CommandEffect s.nic t.nic := by
  simp only [adminOne] at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨data,rd,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨wire,bytes,legal⟩ := request.entry
  have same := Option.some.inj (rd.symm.trans bytes)
  subst wire
  let out := ringEntry enaAcqBase 32 64 s.nic.adminHead
  let u := putField s (out+4) 60 0
  have eq : u.nic = s.nic := field_nic _ _ _ _ _
  have result : CommandEffect s.nic (if i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)
      then (u,i.adminError.toNat) else adminCommand u data out).1.nic := by
    split
    · change CommandEffect s.nic u.nic
      rw [eq]; exact refl _
    · rw [← eq]
      exact (command u out legal (by rw [eq]; exact ids)).1
  rw [← Option.some.inj run]
  apply bump
  repeat' first
    | with_reducible exact result
    | with_reducible apply branch
    | with_reducible apply scalar
    | with_reducible apply failed

theorem admin (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (ids : RxId s.nic)
    (regs : NicBar.AdminRegs cfg s.ram) (request : CommandAt s.nic.adminHead s.ram tail) :
    CommandEffect s.nic (adminNotify i s tail).nic := by
  simp only [adminNotify,Id.run,pure,regs.aq,regs.acq,regs.aqCaps,regs.acqCaps,
    show 0x400020 % 65536 = 32 from rfl,show min 32 32 = 32 by decide,request.next]
  split
  · exact .refl _
  split
  · exact .refl _
  change CommandEffect s.nic (consume (adminOne i enaAqBase enaAcqBase 32 32) s 1).nic
  rw [consume]
  cases run : adminOne i enaAqBase enaAcqBase 32 32 s with
  | none => exact .refl _
  | some t => exact one i ids request run

end CommandEffect

end Kernel.Proofs.Direct.RunService
