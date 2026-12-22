import Kernel.Proofs.DmaRunFetch
import Kernel.Proofs.DmaRunDoorPending

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s a : Kernel.Proofs.Checked.Ena.Step cfg m} {t b : Kernel.Proofs.Checked.Ena.Step cfg n}

theorem Same.queue (h : Same s t) (tx : Bool) (q : IoQueue) :
    Same (withQueue s tx q) (withQueue t tx q) := by
  simp only [withQueue,h.nic]
  exact ⟨rfl,h.tx,h.log⟩

theorem Same.branch {p : Prop} [Decidable p] (h : Same s t) (k : Same a b) :
    Same (if p then s else a) (if p then t else b) := by
  split <;> assumption

private def Status (l : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) (r : Kernel.Proofs.Checked.Ena.Step cfg n × Nat) : Prop :=
  Same l.1 r.1 ∧ l.2 = r.2

private theorem mark (h : Same s t) (code : Nat) : Status (s,code) (t,code) := ⟨h,rfl⟩

private theorem select {p : Prop} [Decidable p]
    {u v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat} {x y : Kernel.Proofs.Checked.Ena.Step cfg n × Nat}
    (h : Status u x) (k : Status v y) :
    Status (if p then u else v) (if p then x else y) := by
  split <;> assumption

private theorem drop_queue (h : Same s t) :
    Same {s with nic := {s.nic with tx := none}} {t with nic := {t.nic with tx := none}} :=
  ⟨congrArg (fun d => {d with tx := none}) h.nic,h.tx,h.log⟩

private theorem drop_rx (h : Same s t) :
    Same {s with nic := {s.nic with rx := none}} {t with nic := {t.nic with rx := none}} :=
  ⟨congrArg (fun d => {d with rx := none}) h.nic,h.tx,h.log⟩

private theorem destroy (h : Same s t) (cmd : ByteArray) (out : Nat)
    {c : DestroyCommand} (fields : DestroyFields c cmd) :
    Status (adminCommand s cmd out) (adminCommand t cmd out) := by
  cases c
  · obtain ⟨op,_,_⟩ := fields
    simp only [adminCommand,op,destroySq,h.nic,Id.run,pure]
    repeat' first
      | with_reducible apply mark
      | with_reducible exact h
      | with_reducible apply Same.queue
      | with_reducible exact h.ctrl _
      | split
  · obtain ⟨op,_⟩ := fields
    simp only [adminCommand,op,destroyCq,h.nic,Id.run,pure]
    repeat' first
      | with_reducible apply mark
      | with_reducible exact h
      | with_reducible apply Same.queue
      | with_reducible exact h.ctrl _
      | with_reducible apply drop_queue
      | with_reducible apply drop_rx
      | split

private theorem failed (h : Same s t) :
    Same (withCtrl s {s.nic.ctrl with failed := true})
      (withCtrl t {t.nic.ctrl with failed := true}) := by
  rw [h.nic]
  exact h.ctrl _

private theorem advance_head (h : Same s t) (new : Nat) :
    Same {s with nic := {s.nic with adminHead := new}}
      {t with nic := {t.nic with adminHead := new}} :=
  ⟨congrArg (fun d => {d with adminHead := new}) h.nic,h.tx,h.log⟩

def SameEntry (cfg : Ena.Config) (m n : Ram) (head : Nat) : Prop :=
  let addr := ringEntry (cfg.dmaBase + 0x1000) 32 64 head
  readBytes m addr 64 = readBytes n addr 64

private theorem command (h : Same s t) (i : Ena.Input) {c : DestroyCommand}
    (cmd : ByteArray) (fields : DestroyFields c cmd)
    (left : readBytes s.ram (ringEntry enaAqBase 32 64 t.nic.adminHead) 64 = some cmd)
    (right : readBytes t.ram (ringEntry enaAqBase 32 64 t.nic.adminHead) 64 = some cmd) :
    Service.Both Same
      (adminOne i enaAqBase enaAcqBase 32 32 s)
      (adminOne i enaAqBase enaAcqBase 32 32 t) := by
  simp only [adminOne,h.nic,left,right]
  apply Service.Both.common
  intro _
  let out := ringEntry enaAcqBase 32 64 t.nic.adminHead
  have first := h.field (out+4) 60 0 .other
  have result := select (p := (i.adminError != 0 || decide (t.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (mark first i.adminError.toNat) (destroy first cmd out fields)
  apply Service.Both.some
  apply advance_head
  apply Same.field
  apply Same.field
  rw [result.2]
  repeat' first
    | with_reducible apply Same.branch
    | with_reducible apply Same.field
    | with_reducible apply failed
  all_goals exact result.1

theorem mirror_admin (h : Same s t) (i : Ena.Input) (tail : Nat)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (bar : Frame cfg.bar0Range.contains s.ram t.ram)
    (request : TeardownAt s tail)
    (entry : SameEntry cfg s.ram t.ram t.nic.adminHead) :
    Same (adminNotify i s tail) (adminNotify i t tail) := by
  obtain ⟨c,cmd,head,next,rd,fields,stopped⟩ := request.entry
  have hd : t.nic.adminHead = c.index := by rw [← h.nic,head]
  have base : cfg.dmaBase + 0x1000 = enaAqBase := by rw [Config.dmaBase,dma]; rfl
  dsimp only [SameEntry] at entry
  rw [base,hd] at entry
  have other := entry.symm.trans rd
  have right : TeardownAt t tail :=
    ⟨request.regs.keep (bar.mono fun _ hit => hit.bar _),c,cmd,hd,next,other,fields,
      fun eq => by rw [← h.nic]; exact stopped eq⟩
  rw [request.notify i dma,right.notify i dma]
  exact (command h i cmd fields (by rw [hd]; exact rd) (by rw [hd]; exact other)).getD h

end Kernel.Proofs.Direct.DmaRun
