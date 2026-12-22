import Kernel.Proofs.ServiceTailStage
import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

private def Tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (r : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) : Prop := Stage s r.1

private theorem tag (h : Stage s t) (n : Nat) : Tagged s (t,n) := h

private theorem choose {p : Prop} [Decidable p] {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (x : Tagged s a) (y : Tagged s b) : Tagged s (if p then a else b) := by
  split <;> assumption

private theorem create_cq (h : Stage s t) (cmd : ByteArray) {out : Nat}
    (bound : out + 64 ≤ enaBarLo) : Tagged s (createCq t cmd out) := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply Stage.scalar
    | with_reducible apply Stage.queue
    | with_reducible exact h.ctrl _
    | omega
    | split

private theorem create_sq (h : Stage s t) (cmd : ByteArray) {out : Nat}
    (bound : out + 64 ≤ enaBarLo) : Tagged s (createSq t cmd out) := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply Stage.scalar
    | with_reducible apply Stage.queue
    | with_reducible exact h.ctrl _
    | omega
    | split

private theorem destroy (h : Stage s t) :
    Stage s { t with nic := { t.nic with tx := none } } := ⟨h.bar,h.reset,h.head⟩

private theorem destroy_rx (h : Stage s t) :
    Stage s { t with nic := { t.nic with rx := none } } := ⟨h.bar,h.reset,h.head⟩

private theorem destroy_sq (h : Stage s t) (cmd : ByteArray) : Tagged s (destroySq t cmd) := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply Stage.queue
    | with_reducible exact h.ctrl _
    | split

private theorem destroy_cq (h : Stage s t) (cmd : ByteArray) : Tagged s (destroyCq t cmd) := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply Stage.queue
    | with_reducible exact h.ctrl _
    | with_reducible apply destroy
    | with_reducible apply destroy_rx
    | split

private theorem Stage.words (h : Stage s t) {a : Nat} (ws : List Nat)
    (bound : a + 4 * ws.length ≤ enaBarLo) : Stage s (putWords t a ws) := by
  have go (xs : List Nat) (i : Nat) (u : Kernel.Proofs.Checked.Ena.Step cfg m) (p : Stage s u)
      (le : a + 4 * (i + xs.length) ≤ enaBarLo) :
      Stage s ((xs.zipIdx i).foldl (fun y (w,j) => putField y (a + 4*j) 4 w) u) := by
    induction xs generalizing i u with
    | nil => exact p
    | cons w xs ih =>
      rw [List.length_cons] at le
      exact ih (i+1) _ (p.scalar (a := a + 4*i) (len := 4) w .other (by omega)) (by omega)
  exact go ws 0 t h (by omega)

private theorem command (h : Stage s t) (cmd : ByteArray) {out : Nat}
    (bound : out + 64 ≤ enaBarLo) : Tagged s (adminCommand t cmd out) := by
  have mac : cfg.mac.toBytes.size = 6 := rfl
  simp only [adminCommand]
  split
  · exact create_sq h _ bound
  · exact destroy_sq h _
  · exact create_cq h _ bound
  · exact destroy_cq h _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible apply tag
      | with_reducible exact h
      | with_reducible apply Stage.ctrl
      | with_reducible apply Stage.scalar
      | with_reducible apply Stage.bytes
      | with_reducible apply Stage.words
      | omega
      | simp only [List.length_cons,List.length_nil]
      | split

private theorem fail (h : Stage s t) :
    Stage s (withCtrl t {t.nic.ctrl with failed := true}) := h.ctrl _

private theorem Stable.advance (h : Stage s t) (head : Nat) :
    Stable s { t with nic := { t.nic with adminHead := head } } := ⟨h.bar,h.reset⟩

theorem admin_one_stable (t : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (aq acq depth cdepth : Nat)
    (v : ringValid cfg acq cdepth 64 = true) :
    Upon (Stable t) (adminOne i aq acq depth cdepth t) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro cmd _
  let out := ringEntry acq cdepth 64 t.nic.adminHead
  have bound : out + 64 ≤ enaBarLo := dma_below (ring_inside v _)
  let initial := (Stage.refl t).scalar (a := out+4) (len := 60) 0 .other (by omega)
  have result := choose (p := (i.adminError != 0 || decide (t.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (tag initial i.adminError.toNat) (command initial cmd bound)
  apply Upon.some
  apply Stable.advance
  apply Stage.scalar
  · apply Stage.scalar
    · repeat' first
        | with_reducible apply Stage.branch
        | with_reducible apply Stage.scalar
        | with_reducible apply fail
      all_goals first | exact result | omega
    · omega
  · omega

theorem admin_stable (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat) :
    Stable s (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  split
  · exact .refl _
  split
  · exact .refl _
  · rename_i hv
    have v : ringValid cfg (regWord cfg s.ram Reg.acqBase 8)
        (regWord cfg s.ram Reg.acqCaps 4 % 65536) 64 = true := by
      simp at hv
      exact hv.2
    split
    · refine Upon.loop (P := Stable s) ?_ (.refl s) _
      intro t ht
      apply (admin_one_stable t i _ _ _ _ v).mono
      intro u hu
      exact ht.trans hu
    · exact .refl _

end Shadow

end Kernel.Proofs.Direct.Service
