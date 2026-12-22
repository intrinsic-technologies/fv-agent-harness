import Kernel.Proofs.DmaRunTaggedWrites

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m} {out : Nat}

private structure InSlot (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) (t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  bound : out + 64 ≤ 2^64
  writes : TaggedWrites s t .other (fun a => out ≤ a ∧ a < out + 64)

namespace InSlot

private theorem scalar (h : InSlot s out t) {a n : Nat} (v : Nat)
    (lo : out ≤ a) (hi : a+n ≤ out+64) : InSlot s out (putField t a n v) :=
  ⟨h.bound,h.writes.field _ (Nat.le_trans hi h.bound) (fun _ _ => by omega)⟩

private theorem bytes (h : InSlot s out t) {a : Nat} (v : ByteArray)
    (lo : out ≤ a) (hi : a+v.size ≤ out+64) : InSlot s out (putBytes t a v) :=
  ⟨h.bound,h.writes.bytes _ (Nat.le_trans hi h.bound) (fun _ _ => by omega)⟩

private theorem words (h : InSlot s out t) (ws : List Nat) (short : ws.length ≤ 14) :
    InSlot s out (putWords t (out+8) ws) := by
  apply List.foldlRecOn (motive := InSlot s out) _ _ h
  rintro y prev ⟨v,j⟩ mem
  have bound : j < ws.length + 0 := List.snd_lt_of_mem_zipIdx mem
  exact prev.scalar v (by omega) (by omega)

private theorem device (h : InSlot s out t) (d : Ena.Device) :
    InSlot s out {t with nic := d} := ⟨h.bound,h.writes⟩

private theorem ctrl (h : InSlot s out t) (c : ControllerState) :
    InSlot s out (withCtrl t c) := ⟨h.bound,h.writes⟩

private theorem setQueue (h : InSlot s out t) (tx : Bool) (q : IoQueue) :
    InSlot s out (withQueue t tx q) := ⟨h.bound,h.writes⟩

private theorem branch {p : Prop} [Decidable p] (h : InSlot s out t) (g : InSlot s out u) :
    InSlot s out (if p then t else u) := by split <;> assumption

private def Tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) (r : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) :=
  InSlot s out r.1

private theorem tag (h : InSlot s out t) (n : Nat) : Tagged s out (t,n) := h

private theorem choose {p : Prop} [Decidable p] {x y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (a : Tagged s out x) (b : Tagged s out y) : Tagged s out (if p then x else y) := by
  split <;> assumption

private theorem create_cq (h : InSlot s out t) (cmd : ByteArray) :
    Tagged s out (createCq t cmd out) := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply setQueue
    | with_reducible exact h.ctrl _
    | split
    | omega

private theorem create_sq (h : InSlot s out t) (cmd : ByteArray) :
    Tagged s out (createSq t cmd out) := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply setQueue
    | with_reducible exact h.ctrl _
    | split
    | omega

private theorem destroy_sq (h : InSlot s out t) (cmd : ByteArray) :
    Tagged s out (destroySq t cmd) := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply setQueue
    | with_reducible exact h.ctrl _
    | split

private theorem destroy_cq (h : InSlot s out t) (cmd : ByteArray) :
    Tagged s out (destroyCq t cmd) := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply setQueue
    | with_reducible exact h.ctrl _
    | with_reducible apply device
    | split

private theorem command (h : InSlot s out t) (cmd : ByteArray) :
    Tagged s out (adminCommand t cmd out) := by
  have mac : cfg.mac.toBytes.size = 6 := rfl
  simp only [adminCommand]
  split
  · exact h.create_sq _
  · exact h.destroy_sq _
  · exact h.create_cq _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible apply tag
      | with_reducible exact h
      | with_reducible apply ctrl
      | with_reducible apply scalar
      | with_reducible apply bytes
      | with_reducible apply words
      | split
      | decide
      | simp only [List.length_cons,List.length_nil]
      | omega

end InSlot

theorem admin_one_tagged (i : Ena.Input) {aq depth : Nat}
    (run : adminOne i aq enaAcqBase depth 32 s = some t) :
    let out := ringEntry enaAcqBase 32 64 s.nic.adminHead
    TaggedWrites s t .other (fun a => out ≤ a ∧ a < out + 64) := by
  let out := ringEntry enaAcqBase 32 64 s.nic.adminHead
  have base : InSlot s out s := by
    refine ⟨?_,.refl _⟩
    change 0x1602000 + s.nic.adminHead % 32 * 64 + 64 ≤ 2^64
    omega
  simp only [adminOne] at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cmd,_,run⟩ := Option.bind_eq_some_iff.mp run
  have first := base.scalar (a := out+4) (n := 60) 0 (by omega) (by omega)
  have result := InSlot.choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (first.tag i.adminError.toNat) (first.command cmd)
  have step := Option.some.inj run
  rw [← step]
  apply InSlot.writes (out := out)
  apply InSlot.device
  repeat' first
    | with_reducible apply InSlot.branch
    | with_reducible apply InSlot.scalar
    | with_reducible apply InSlot.ctrl
    | exact result
    | omega

private theorem consume_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (aq depth n : Nat) :
    TaggedWrites s (consume (adminOne i aq enaAcqBase depth 32) s n) .other
      (fun a => 0x1602000 ≤ a ∧ a < 0x1602800) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    rw [consume]
    cases hit : adminOne i aq enaAcqBase depth 32 s with
    | none => exact .refl _
    | some t =>
      refine TaggedWrites.trans ?_ (ih t)
      apply (admin_one_tagged i hit).mono
      intro a ha
      change 0x1602000 + s.nic.adminHead % 32 * 64 ≤ a ∧
        a < 0x1602000 + s.nic.adminHead % 32 * 64 + 64 at ha
      omega

theorem admin_tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat)
    (base : regWord cfg s.ram Reg.acqBase 8 = 0x1602000)
    (depth : regWord cfg s.ram Reg.acqCaps 4 % 65536 = 32) :
    TaggedWrites s (adminNotify i s tail) .other (fun a => 0x1602000 ≤ a ∧ a < 0x1602800) := by
  simp only [adminNotify,Id.run,pure,base,depth]
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact consume_writes s i _ _ _
  · exact .refl _

theorem admin_one_writes (i : Ena.Input) {aq depth : Nat}
    (run : adminOne i aq enaAcqBase depth 32 s = some t) :
    let out := ringEntry enaAcqBase 32 64 s.nic.adminHead
    WritesIn s t (fun a => out ≤ a ∧ a < out + 64) :=
  (admin_one_tagged i run).writes

end Kernel.Proofs.Direct.DmaRun
