import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

theorem Memory.host (h : Memory cfg m n) (a : Nat) :
    hostValid cfg m a = hostValid cfg n a := by
  unfold hostValid
  cases v : cfg.inDma a 196 with
  | false => simp
  | true => rw [h.dma v]

theorem Memory.rss (h : Memory cfg m n) (cmd : ByteArray) :
    rssValid cfg m cmd = rssValid cfg n cmd := by
  dsimp only [rssValid]
  cases v : cfg.inDma (field cmd 8 8) 512 with
  | false => simp
  | true => rw [h.dma v]

namespace Pair

theorem create_cq (h : Pair s t) (cmd : ByteArray) (out : Nat) :
    Tagged (createCq s cmd out) (createCq t cmd out) := by
  simp only [createCq,h.nic,Id.run,pure,bind]
  repeat' first
    | with_reducible apply Pair.tag
    | with_reducible exact h
    | with_reducible apply Pair.scalar
    | with_reducible apply Pair.setQueue
    | with_reducible exact h.ctrl _
    | split

theorem create_sq (h : Pair s t) (cmd : ByteArray) (out : Nat) :
    Tagged (createSq s cmd out) (createSq t cmd out) := by
  simp only [createSq,h.nic,Id.run,pure]
  repeat' first
    | with_reducible apply Pair.tag
    | with_reducible exact h
    | with_reducible apply Pair.scalar
    | with_reducible apply Pair.setQueue
    | with_reducible exact h.ctrl _
    | split

private theorem destroy_sq (h : Pair s t) (cmd : ByteArray) :
    Tagged (destroySq s cmd) (destroySq t cmd) := by
  simp only [destroySq,h.nic,Id.run,pure]
  repeat' first
    | with_reducible apply Pair.tag
    | with_reducible exact h
    | with_reducible apply Pair.setQueue
    | with_reducible exact h.ctrl _
    | split

private theorem tx_destroyed (h : Pair s t) :
    Pair {s with nic := {s.nic with tx := none}} {t with nic := {t.nic with tx := none}} := by
  rw [h.nic]
  exact h.device _

private theorem rx_destroyed (h : Pair s t) :
    Pair {s with nic := {s.nic with rx := none}} {t with nic := {t.nic with rx := none}} := by
  rw [h.nic]
  exact h.device _

private theorem destroy_cq (h : Pair s t) (cmd : ByteArray) :
    Tagged (destroyCq s cmd) (destroyCq t cmd) := by
  simp only [destroyCq,h.nic,Id.run,pure]
  repeat' first
    | with_reducible apply Pair.tag
    | with_reducible exact h
    | with_reducible apply Pair.setQueue
    | with_reducible exact h.ctrl _
    | with_reducible apply tx_destroyed
    | with_reducible apply rx_destroyed
    | split

private theorem choose {p : Prop} [Decidable p]
    {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat} {c d : Kernel.Proofs.Checked.Ena.Step cfg n × Nat}
    (x : Tagged a c) (y : Tagged b d) : Tagged (if p then a else b) (if p then c else d) := by
  split <;> assumption

theorem admin_operation (h : Pair s t) (cmd : ByteArray) (out : Nat) :
    Tagged (adminCommand s cmd out) (adminCommand t cmd out) := by
  simp only [adminCommand,h.nic,h.mem.host,h.mem.rss]
  split
  · exact h.create_sq _ _
  · exact h.destroy_sq _
  · exact h.create_cq _ _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible apply Pair.tag
      | with_reducible exact h
      | with_reducible apply Pair.ctrl
      | with_reducible apply Pair.scalar
      | with_reducible apply Pair.bytes
      | with_reducible apply Pair.words
      | split

private theorem update_head (h : Pair s t) (head : Nat) :
    Pair {s with nic := {s.nic with adminHead := head}}
      {t with nic := {t.nic with adminHead := head}} := by
  rw [h.nic]
  exact h.device _

private theorem fail_request (h : Pair s t) :
    Pair (withCtrl s {s.nic.ctrl with failed := true})
      (withCtrl t {t.nic.ctrl with failed := true}) := by
  rw [h.nic]
  exact h.ctrl _

theorem branch {p : Prop} [Decidable p]
    {a b : Kernel.Proofs.Checked.Ena.Step cfg m} {c d : Kernel.Proofs.Checked.Ena.Step cfg n}
    (x : Pair a c) (y : Pair b d) : Pair (if p then a else b) (if p then c else d) := by
  split <;> assumption

theorem command (h : Pair s t) (i : Ena.Input) (aq acq depth cdepth : Nat)
    (v : ringValid cfg aq depth 64 = true) :
    Both Pair (adminOne i aq acq depth cdepth s) (adminOne i aq acq depth cdepth t) := by
  simp only [adminOne,h.nic,h.mem.ring v]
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
  apply update_head
  apply Pair.scalar
  apply Pair.scalar
  rw [result.2]
  repeat' first
    | with_reducible apply branch
    | with_reducible apply Pair.scalar
    | with_reducible apply fail_request
  all_goals exact result.1

theorem admin (h : Pair s t) (i : Ena.Input) (tail : Nat) :
    Pair (adminNotify i s tail) (adminNotify i t tail) := by
  simp only [adminNotify,Id.run,pure,h.nic,
    h.mem.reg (off := Reg.aqBase) (len := 8) (by decide),
    h.mem.reg (off := Reg.acqBase) (len := 8) (by decide),
    h.mem.reg (off := Reg.aqCaps) (len := 4) (by decide),
    h.mem.reg (off := Reg.acqCaps) (len := 4) (by decide)]
  split
  · exact h
  split
  · exact h
  · rename_i hv
    have v : ringValid cfg (regWord cfg t.ram Reg.aqBase 8)
        (regWord cfg t.ram Reg.aqCaps 4 % 65536) 64 = true := by
      simp at hv
      exact hv.1.2
    split
    · exact Pair.consume (fun _ _ hs => hs.command _ _ _ _ _ v) h _
    · exact h

end Pair

end Kernel.Proofs.Direct.Service
