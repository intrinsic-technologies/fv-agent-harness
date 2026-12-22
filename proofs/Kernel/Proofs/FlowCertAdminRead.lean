import Kernel.Proofs.FlowCertAdminPublish
import Kernel.Proofs.FlowCertNotify
import Kernel.Proofs.FlowCertRss
import Kernel.Proofs.DmaRunInputs

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def AqBytes (m : Ram) (h : Nat) (wire : ByteArray) : Prop :=
  wire.size = 64 ∧ ∀ i < 64, peek m (BitVec.ofNat 64 (enaAqBase + h*64+i)) = some wire[i]!

variable {m : Ram} {h : Nat} {data : ByteArray}

theorem AqBytes.read (bytes : AqBytes m h data) (hh : h < 32) :
    readBytes m (ringEntry enaAqBase 32 64 h) 64 = some data := by
  have read := NicBar.readBytes_eq (m := m) (a := enaAqBase + h*64) (data := data)
    (fun i hi => bytes.2 i (by rw [bytes.1] at hi; exact hi))
  rw [bytes.1] at read
  rw [ringEntry,Nat.mod_eq_of_lt hh]
  exact read

end Kernel.Proofs.Direct.NicAdmin

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {m : Ram} {h : Nat} {cmd : ByteArray} {d : Ena.Device}

theorem wireStep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (head : s.nic.adminHead = h)
    (early : h < 11) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram h (wire h cmd)) :
    let t := putField s (slot h + 4) 60 0
    let result := if i.adminError != 0 then (t,i.adminError.toNat)
      else adminCommand t (wire h cmd) (slot h)
    adminOne i enaAqBase enaAcqBase 32 32 s = some (publish i h h result.2 result.1) := by
  exact wireStepRead s i head early openAQ (bytes.read (by omega))

theorem clearedSlot (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) (h : Nat) :
    (putField s (slot h + 4) 60 0).nic = s.nic := by
  obtain ⟨lo,hi⟩ := slot_range h
  exact (acqStored dma s 0 (a := slot h + 4) (n := 60) (by omega) (by omega)).nic

private theorem publishedResult {orig : Ena.Device} (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (h : Nat) (u : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat)
    (cleared : u.nic = orig) (effect : v.2 = 0 ∧ v.1.nic = d) :
    let result := if i.adminError != 0 then (u,i.adminError.toNat) else v
    (publish i h h result.2 result.1).nic =
      completedDevice (if i.adminError != 0 then orig else d) i (h+1) := by
  intro result
  have code : result.2 = i.adminError.toNat := by
    unfold result
    split
    · rfl
    · rename_i normal
      have zero : i.adminError = 0 := by simpa using normal
      rw [zero]
      exact effect.1
  have state : result.1.nic = if i.adminError != 0 then orig else d := by
    unfold result
    split
    · exact cleared
    · exact effect.2
  rw [publish_nic dma,code,state]
  rfl

theorem wireDevice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = h)
    (early : h < 11) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram h (wire h cmd))
    (effect : let t := putField s (slot h + 4) 60 0
              let v := adminCommand t (wire h cmd) (slot h)
              v.2 = 0 ∧ v.1.nic = d) :
    let t := adminNotify i s (h+1)
    t.nic = completedDevice (if i.adminError != 0 then s.nic else d) i (h+1) ∧
      adminOne i enaAqBase enaAcqBase 32 32 s = some t := by
  have run := wireStep s i head early openAQ bytes
  dsimp only at run effect ⊢
  rw [notifyOne dma regs head early run]
  exact ⟨publishedResult (d := d) (orig := s.nic) dma i h _
    (adminCommand (putField s (slot h + 4) 60 0) (wire h cmd) (slot h))
    (clearedSlot s dma h) effect,run⟩

theorem clearedInput (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) (h : Nat) :
    Frame (fun p => enaAcqBase + 2048 ≤ p.toNat) s.ram (putField s (slot h + 4) 60 0).ram := by
  obtain ⟨lo,hi⟩ := slot_range h
  have log := (acqStored dma s 0 (a := slot h + 4) (n := 60) (by omega) (by omega)).log
  obtain ⟨ws,trace,addresses,_⟩ := log
  have away : DmaRun.JournalAway (fun p => enaAcqBase + 2048 ≤ p.toNat) ws := by
    intro w hw high
    have atSlot : w.addr.toNat ∈ (List.range 60).map (slot h + 4 + ·) := by
      rw [← addresses]
      exact List.mem_map_of_mem hw
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp atSlot
    have := List.mem_range.mp hj
    omega
  have ram : (putField s (slot h + 4) 60 0).ram = replayWrites s.ram ws := by
    let t := putField s (slot h + 4) 60 0
    calc
      t.ram = replayWrites m t.journal := t.replayed.symm
      _ = replayWrites (replayWrites m s.journal) ws := by
        rw [trace]
        simp only [replayWrites,List.foldl_append]
      _ = replayWrites s.ram ws := congrArg (fun r => replayWrites r ws) s.replayed
  rw [ram]
  exact away.replay _

theorem RssZero.step {s : Kernel.Proofs.Checked.Ena.Step cfg m} (zero : RssZero s.ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) : RssZero (putField s (slot 9 + 4) 60 0).ram := by
  intro j hj
  refine (clearedInput s dma 9 _ ?_).trans (zero j hj)
  change 0x1602800 ≤ (BitVec.ofNat 64 0x1609000 + BitVec.ofNat 64 j).toNat
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem rssNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 9)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (openAQ : s.nic.ctrl.wedged = false) (bytes : AqBytes s.ram 9 (wire 9 queueBytes)) (zero : RssZero s.ram) :
    (adminNotify i s 10).nic =
      completedDevice (if i.adminError != 0 then s.nic
        else {s.nic with ctrl := {s.nic.ctrl with rss := true}}) i 10 := by
  let u := putField s (slot 9 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 9
  have effect := RssZero.enable u (zero.step (s := s) dma) dma
    (by rw [same,head]) (by rw [same,ready]) (by rw [same,ok]) (slot 9)
  refine (wireDevice (d := {s.nic with ctrl := {s.nic.ctrl with rss := true}})
    s i dma regs head (by decide) openAQ bytes ?_).1
  change (adminCommand u (wire 9 queueBytes) (slot 9)).2 = 0 ∧
    (adminCommand u (wire 9 queueBytes) (slot 9)).1.nic =
      {s.nic with ctrl := {s.nic.ctrl with rss := true}}
  rw [effect]
  simp [withCtrl,same]

end Kernel.Proofs.Direct.FlowCert
