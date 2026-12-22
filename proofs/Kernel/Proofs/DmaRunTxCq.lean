import Kernel.Proofs.DmaRunBurst
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}
  {p id : Nat} {fenced : Bool}

theorem Burst.tx {xs : List Nat} (h : Burst s t (.txCq id p fenced) xs)
    (start : Dma.txCompletionWrites s.journal = []) :
    (Dma.txCompletionWrites t.journal).map (fun x => x.addr.toNat) = xs ∧
    (∀ x ∈ Dma.txCompletionWrites t.journal, x.cause = .txCq id p fenced) ∧
    Dma.aenqWrites t.journal = Dma.aenqWrites s.journal ∧
    Dma.otherWrites t.journal = Dma.otherWrites s.journal := by
  obtain ⟨ws,eq,addr,tag⟩ := h
  have all : Dma.txCompletionWrites ws = ws := by
    apply List.filter_eq_self.mpr
    intro x hx
    rw [tag x hx]
  have ev : Dma.aenqWrites ws = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [tag x hx]
    exact Bool.false_ne_true
  have other : Dma.otherWrites ws = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [tag x hx]
    exact Bool.false_ne_true
  have out : Dma.txCompletionWrites t.journal = ws := by
    rw [eq,Dma.txCompletionWrites,List.filter_append]
    change Dma.txCompletionWrites s.journal ++ Dma.txCompletionWrites ws = ws
    rw [start,all,List.nil_append]
  rw [out]
  refine ⟨addr,tag,?_,?_⟩
  · rw [eq,Dma.aenqWrites,List.filter_append]
    exact (congrArg (Dma.aenqWrites s.journal ++ ·) ev).trans (List.append_nil _)
  · rw [eq,Dma.otherWrites,List.filter_append]
    exact (congrArg (Dma.otherWrites s.journal ++ ·) other).trans (List.append_nil _)

theorem tx_cq_stores (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (id p : Nat) (fenced : Bool) :
    let out := ringEntry (cfg.dmaBase + 0x3000) 256 8 p
    let cause := DmaCause.txCq id p fenced
    let a := putField (putField s out 2 id cause) (out + 2) 1 0 cause
    let b := putField a (out + 4) 4 0 cause
    Stored s (putByte b (out + 3) (phase p 256).toUInt8 cause) cause
      (Dma.txCompletionAddresses p) := by
  let a := enaTxCqBase + 8 * (p % 256)
  let c := DmaCause.txCq id p fenced
  have addr : ringEntry (cfg.dmaBase + 0x3000) 256 8 p = a := by
    unfold ringEntry a
    rw [Nat.mul_comm (p % 256),Ena.Config.dmaBase,dma]
    rfl
  have lo : 0x1603000 ≤ a := Nat.le_add_right _ _
  have hi : a + 8 ≤ 0x1603800 := by
    change 0x1603000 + 8 * (p % 256) + 8 ≤ 0x1603800
    omega
  let x := putField s a 2 id c
  let y := putField x (a + 2) 1 0 c
  let z := putField y (a + 4) 4 0 c
  have fx := stored_field s (a := a) (n := 2) id c (fun j hj => target dma (by omega))
  have fy := stored_field x (a := a+2) (n := 1) 0 c (fun j hj => target dma (by omega))
  have fz := stored_field y (a := a+4) (n := 4) 0 c (fun j hj => target dma (by omega))
  have last := stored_byte z (a := a+3) (phase p 256).toUInt8 c (target dma (by omega))
  dsimp only
  rw [addr]
  exact ((fx.trans fy).trans fz).trans last

def completeId (d : Ena.Device) (rest : List Nat) : Ena.Device :=
  {d with ctrl := {d.ctrl with txPending := rest, txCompleted := d.ctrl.txCompleted + 1}}

def Completion (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  t = s ∨ ∃ id rest,
    s.nic.ctrl.txPending = id :: rest ∧ t.nic = completeId s.nic rest ∧
    t.txFrames = s.txFrames ∧
    Burst s t (.txCq id s.nic.ctrl.txCompleted s.nic.txFenced)
      (Dma.txCompletionAddresses s.nic.ctrl.txCompleted)

def TxTarget (d : Ena.Device) : Prop :=
  d.ctrl.txPending ≠ [] →
    (d.tx.map (·.cqBase)).getD d.ctrl.txCqBase = enaTxCqBase ∧
    (d.tx.map (·.depth)).getD d.ctrl.txDepth = 256

theorem TxTarget.live {d : Ena.Device} {q : IoQueue} (queue : d.tx = some q)
    (base : q.cqBase = enaTxCqBase) (depth : q.depth = 256) : TxTarget d := by
  intro _
  rw [queue]
  exact ⟨base,depth⟩

theorem TxTarget.latched {d : Ena.Device} (gone : d.tx = none)
    (base : d.ctrl.txCqBase = enaTxCqBase) (depth : d.ctrl.txDepth = 256) : TxTarget d := by
  intro _
  rw [gone]
  exact ⟨base,depth⟩

theorem completion (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ready : Bool)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (layout : TxTarget s.nic) :
    Completion s (completeTx s ready) := by
  dsimp only [completeTx]
  split
  · exact .inl rfl
  · rename_i id rest pending
    obtain ⟨base,depth⟩ := layout (by rw [pending]; exact List.cons_ne_nil _ _)
    rw [base,depth]
    split
    · have writes := tx_cq_stores s dma id s.nic.ctrl.txCompleted s.nic.txFenced
      have same : cfg.dmaBase + 0x3000 = enaTxCqBase := by rw [Config.dmaBase,dma]; rfl
      rw [same] at writes
      exact .inr ⟨id,rest,pending,
        congrArg (fun d => {d with ctrl := (completeId s.nic rest).ctrl}) writes.nic,
        writes.tx,writes.log⟩
    · exact .inl rfl

end Kernel.Proofs.Direct.DmaRun
