import Kernel.Proofs.NicExecCommandState
import Kernel.Proofs.RunServiceFields

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}

structure BeforeIo (d : Ena.Device) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  idle : Inactive s.nic
  backlog : d.ctrl.rxBacklog = [] → s.nic.ctrl.rxBacklog = []

namespace BeforeIo

theorem start (cfg : Ena.Config) (m : Ram) (idle : Inactive d) :
    BeforeIo d (beginStep cfg d m) := ⟨idle,id⟩

private theorem scalar (h : BeforeIo d s) (a n v : Nat) :
    BeforeIo d (putField s a n v) := by
  have eq := RunService.field_nic s a n v .other
  exact ⟨eq.symm ▸ h.idle, fun b => by rw [eq]; exact h.backlog b⟩

private theorem bytes (h : BeforeIo d s) (a : Nat) (b : ByteArray) :
    BeforeIo d (putBytes s a b) := by
  have eq := RunService.bytes_nic s a b .other
  exact ⟨eq.symm ▸ h.idle, fun b => by rw [eq]; exact h.backlog b⟩

private theorem words (h : BeforeIo d s) (a : Nat) (ws : List Nat) :
    BeforeIo d (putWords s a ws) := by
  apply List.foldlRecOn (motive := BeforeIo d) _ _ h
  exact fun _ prev _ _ => prev.scalar _ _ _

private theorem ctrl (h : BeforeIo d s) (c : ControllerState)
    (rd : c.readRequest = s.nic.ctrl.readRequest) (tx : c.txTail = s.nic.ctrl.txTail)
    (ids : c.txPending = s.nic.ctrl.txPending) (pool : c.rxPool = s.nic.ctrl.rxPool)
    (rx : c.pendingRx = s.nic.ctrl.pendingRx) (rest : c.rxBacklog = s.nic.ctrl.rxBacklog) :
    BeforeIo d (withCtrl s c) :=
  ⟨⟨rd.trans h.idle.read,tx.trans h.idle.tail,ids.trans h.idle.pending,
    pool.trans h.idle.pool,rx.trans h.idle.receive⟩,fun b => rest.trans (h.backlog b)⟩

private theorem head (h : BeforeIo d s) (n : Nat) :
    BeforeIo d {s with nic := {s.nic with adminHead := n}} :=
  ⟨⟨h.idle.read,h.idle.tail,h.idle.pending,h.idle.pool,h.idle.receive⟩,h.backlog⟩

private theorem changeQueue (h : BeforeIo d s) (tx : Bool) (q : IoQueue) :
    BeforeIo d (withQueue s tx q) := by
  cases tx <;> exact ⟨⟨h.idle.read,h.idle.tail,h.idle.pending,h.idle.pool,h.idle.receive⟩,h.backlog⟩

private theorem branch {p : Prop} [Decidable p] (h : BeforeIo d s) (g : BeforeIo d t) :
    BeforeIo d (if p then s else t) := by split <;> assumption

private theorem choose {p : Prop} [Decidable p] {x y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (h : BeforeIo d x.1) (g : BeforeIo d y.1) :
    BeforeIo d (if p then x else y).1 := by split <;> assumption

private theorem create_cq (h : BeforeIo d s) (cmd : ByteArray) (out : Nat) :
    BeforeIo d (createCq s cmd out).1 := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply changeQueue
    | with_reducible exact h.ctrl _ rfl rfl rfl rfl rfl rfl
    | split

private theorem create_sq (h : BeforeIo d s) (cmd : ByteArray) (out : Nat) :
    BeforeIo d (createSq s cmd out).1 := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply changeQueue
    | with_reducible exact h.ctrl _ rfl rfl rfl rfl rfl rfl
    | split

private theorem destroy_sq (h : BeforeIo d s) (cmd : ByteArray) :
    BeforeIo d (destroySq s cmd).1 := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply changeQueue
    | split
  all_goals
    first
    | exact ⟨⟨h.idle.read,rfl,h.idle.pending,h.idle.pool,h.idle.receive⟩,h.backlog⟩
    | exact ⟨⟨h.idle.read,h.idle.tail,h.idle.pending,rfl,rfl⟩,fun _ => rfl⟩

private theorem destroy_cq (h : BeforeIo d s) (cmd : ByteArray) :
    BeforeIo d (destroyCq s cmd).1 := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply changeQueue
    | split
  all_goals
    first
    | exact ⟨⟨h.idle.read,h.idle.tail,h.idle.pending,h.idle.pool,h.idle.receive⟩,h.backlog⟩
    | exact ⟨⟨h.idle.read,rfl,h.idle.pending,h.idle.pool,h.idle.receive⟩,h.backlog⟩
    | exact ⟨⟨h.idle.read,h.idle.tail,h.idle.pending,rfl,rfl⟩,fun _ => rfl⟩

theorem command (h : BeforeIo d s) (cmd : ByteArray) (out : Nat) :
    BeforeIo d (adminCommand s cmd out).1 := by
  simp only [adminCommand]
  split
  · exact h.create_sq _ _
  · exact h.destroy_sq _
  · exact h.create_cq _ _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible exact h
      | with_reducible exact h.ctrl _ rfl rfl rfl rfl rfl rfl
      | with_reducible apply scalar
      | with_reducible apply bytes
      | with_reducible apply words
      | split

private theorem one (h : BeforeIo d s) (i : Ena.Input) {aq acq depth cdepth : Nat}
    (run : adminOne i aq acq depth cdepth s = some t) : BeforeIo d t := by
  simp only [adminOne] at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cmd,_,run⟩ := Option.bind_eq_some_iff.mp run
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  let u := putField s (out+4) 60 0
  have first : BeforeIo d u := h.scalar _ _ _
  have result := choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
      (x := (u,i.adminError.toNat)) (y := adminCommand u cmd out) first (first.command cmd out)
  rw [← Option.some.inj run]
  apply head
  repeat' first
    | with_reducible apply branch
    | with_reducible apply scalar
    | exact result
    | exact result.ctrl _ rfl rfl rfl rfl rfl rfl

private theorem many (h : BeforeIo d s) (i : Ena.Input) (aq acq depth cdepth count : Nat) :
    BeforeIo d (consume (adminOne i aq acq depth cdepth) s count) := by
  induction count generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [consume]
    cases run : adminOne i aq acq depth cdepth s with
    | none => exact h
    | some t => exact ih (h.one i run)

theorem admin (h : BeforeIo d s) (i : Ena.Input) (tail : Nat) :
    BeforeIo d (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  split
  · exact h
  split
  · exact h
  split
  · exact h.many i _ _ _ _ _
  · exact h

end BeforeIo

end Kernel.Proofs.Direct.NicExec.Admin
