import Kernel.Proofs.IngressIoPair

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

namespace IoPair

def Tagged (x : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) (y : Kernel.Proofs.Checked.Ena.Step cfg n × Nat) : Prop :=
  IoPair x.1 y.1 ∧ x.2 = y.2

theorem tag (h : IoPair s t) (code : Nat) : Tagged (s,code) (t,code) := ⟨h,rfl⟩

private theorem choose {p : Prop} [Decidable p]
    {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat} {c d : Kernel.Proofs.Checked.Ena.Step cfg n × Nat}
    (x : Tagged a c) (y : Tagged b d) : Tagged (if p then a else b) (if p then c else d) := by
  split <;> assumption

private theorem words (h : IoPair s t) (a : Nat) (ws : List Nat) :
    IoPair (putWords s a ws) (putWords t a ws) := by
  unfold putWords
  exact List.foldl_rel (r := IoPair) h (fun _ _ _ _ p => p.scalar _ _ _ _)

private theorem wedged (h : IoPair s t) : s.nic.ctrl.wedged = t.nic.ctrl.wedged := by
  have eq := congrArg ControllerState.wedged h.ctrlEq
  exact eq

private theorem dropRx (h : IoPair s t) :
    IoPair {s with nic := {s.nic with rx := none}} {t with nic := {t.nic with rx := none}} :=
  ⟨congrArg (fun d => {d with rx := none}) h.dev,h.tx,h.mem,h.log⟩

theorem create_cq (h : IoPair s t) (cmd : ByteArray) (out : Nat) :
    Tagged (createCq s cmd out) (createCq t cmd out) := by
  simp only [createCq,h.queueEq,Id.run,pure,bind,nextFreeCqId,usedCqIds]
  rw [h.restore]
  dsimp only
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply setQueue
    | (with_reducible apply h.ctrlPair; simp only [ctrlView,h.pending,h.backlog])
    | split

theorem create_sq (h : IoPair s t) (cmd : ByteArray) (out : Nat) :
    Tagged (createSq s cmd out) (createSq t cmd out) := by
  simp only [createSq,h.queueEq,Id.run,pure]
  rw [h.restore]
  dsimp only
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply setQueue
    | (with_reducible apply h.ctrlPair; simp only [ctrlView,h.pending,h.backlog])
    | split

private theorem destroy_sq (h : IoPair s t) (cmd : ByteArray) :
    Tagged (destroySq s cmd) (destroySq t cmd) := by
  simp only [destroySq,h.queueEq,Id.run,pure]
  rw [h.restore]
  dsimp only
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply setQueue
    | (with_reducible apply h.ctrlPair; first | rfl | simp only [ctrlView,h.pending,h.backlog])
    | split

private theorem destroy_cq (h : IoPair s t) (cmd : ByteArray) :
    Tagged (destroyCq s cmd) (destroyCq t cmd) := by
  simp only [destroyCq,Id.run,pure]
  rw [h.restore]
  dsimp only
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply setQueue
    | (with_reducible apply h.ctrlPair; first | rfl | simp only [ctrlView,h.pending,h.backlog])
    | with_reducible apply dropTx
    | with_reducible apply dropRx
    | split

private theorem fail (h : IoPair s t) :
    IoPair (withCtrl s {s.nic.ctrl with failed := true})
      (withCtrl t {t.nic.ctrl with failed := true}) :=
  h.ctrl (fun z => {z with failed := true}) (fun _ => rfl)

theorem admin_operation (h : IoPair s t) (cmd : ByteArray) (out : Nat) :
    Tagged (adminCommand s cmd out) (adminCommand t cmd out) := by
  simp only [adminCommand,h.mem.host,h.mem.rss]
  rw [h.restore]
  dsimp only
  split
  · exact h.create_sq _ _
  · exact h.destroy_sq _
  · exact h.create_cq _ _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible apply tag
      | with_reducible exact h
      | (with_reducible apply h.ctrlPair; simp only [ctrlView,h.pending,h.backlog])
      | with_reducible apply scalar
      | with_reducible apply bytes
      | with_reducible apply words
      | split

theorem command (h : IoPair s t) (i : Ena.Input) (acq cdepth : Nat) :
    Both IoPair (adminOne i (cfg.dmaBase + 0x1000) acq 32 cdepth s)
      (adminOne i (cfg.dmaBase + 0x1000) acq 32 cdepth t) := by
  simp only [adminOne,h.wedged,h.adminHead,h.mem.aq]
  apply Both.common
  intro _
  apply Both.common
  intro cmd
  let out := ringEntry acq cdepth 64 t.nic.adminHead
  let initial := h.scalar (out+4) 60 0 .other
  have result := choose (p := (i.adminError != 0 || decide (t.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (initial.tag i.adminError.toNat) (initial.admin_operation cmd out)
  apply Both.some
  apply updateHead
  apply scalar
  apply scalar
  rw [result.2]
  repeat' first
    | with_reducible apply branch
    | with_reducible apply scalar
    | with_reducible apply fail
  all_goals exact result.1

theorem admin (h : IoPair s t) (i : Ena.Input) (tail : Nat) (layout : AqLayout cfg s.ram) :
    IoPair (adminNotify i s tail) (adminNotify i t tail) := by
  simp only [adminNotify,Id.run,pure,h.adminHead,h.wedged,
    ← h.mem.reg (off := Reg.aqBase) (len := 8) (by decide),
    h.mem.reg (off := Reg.acqBase) (len := 8) (by decide),
    ← h.mem.reg (off := Reg.aqCaps) (len := 4) (by decide),
    h.mem.reg (off := Reg.acqCaps) (len := 4) (by decide)]
  split
  · exact h
  split
  · exact h
  · split
    · rw [layout.1,layout.2,show enaAqBase = cfg.dmaBase + 0x1000 by rw [h.mem.base]; rfl]
      exact consumeBoth (fun _ _ p => p.command _ _ _) h _
    · exact h

end IoPair

end Kernel.Proofs.Direct.RunIngress
