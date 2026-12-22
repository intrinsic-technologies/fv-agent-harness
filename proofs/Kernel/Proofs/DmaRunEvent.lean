import Kernel.Proofs.DmaRunBurst
import Kernel.Proofs.NicBarEventSplit

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}
  {i : Ena.Input}

def EventPhase (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Prop :=
  t = s ∨ ∃ ev rest up, s.nic.ctrl.pendingEvents = ev :: rest ∧ ev.size = 64 ∧
    i.eventReady = true ∧ t.nic = drained s.nic up ∧ t.txFrames = s.txFrames ∧
    Burst s t (.aenq s.nic.ctrl.produced) (Dma.aenqAddresses s.nic.ctrl.produced)

private theorem event_addresses (p : Nat) :
    let a := enaAenqBase + 64 * (p % 16)
    (List.range 4).map (a + ·) ++ (List.range 59).map (a + 5 + ·) ++
      (List.range 1).map (a + 4 + ·) = Dma.aenqAddresses p := by
  dsimp only [Dma.aenqAddresses]
  rw [List.map_append,List.map_append,List.map_map]
  have eq : (fun i => enaAenqBase + 64 * (p % 16) + 5 + i) =
      (fun i => enaAenqBase + 64 * (p % 16) + (i + 5)) := by
    funext i
    omega
  rw [eq]
  rfl

theorem event_stores (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (event : ByteArray) (sz : event.size = 64) (owner : Nat) :
    let p := s.nic.ctrl.produced
    let dst := ringEntry (cfg.dmaBase + 0x7000) 16 64 p
    let cause := DmaCause.aenq p
    let a := putBytes s dst (event.extract 0 4) cause
    let b := putBytes a (dst + 5) (event.extract 5 64) cause
    Stored s (putField b (dst + 4) 1 owner cause) cause (Dma.aenqAddresses p) := by
  let p := s.nic.ctrl.produced
  let a := enaAenqBase + 64 * (p % 16)
  let c := DmaCause.aenq p
  have addr : ringEntry (cfg.dmaBase + 0x7000) 16 64 p = a := by
    unfold ringEntry a
    rw [Nat.mul_comm (p % 16),Ena.Config.dmaBase,dma]
    rfl
  have lo : 0x1607000 ≤ a := Nat.le_add_right _ _
  have hi : a + 64 ≤ 0x1607400 := by
    change 0x1607000 + 64 * (p % 16) + 64 ≤ 0x1607400
    omega
  have x : (event.extract 0 4).size = 4 := by rw [ByteArray.size_extract,sz]; decide
  have y : (event.extract 5 64).size = 59 := by rw [ByteArray.size_extract,sz]; decide
  let first := putBytes s a (event.extract 0 4) c
  let last := putBytes first (a + 5) (event.extract 5 64) c
  have left := stored_bytes s (a := a) (event.extract 0 4) c
    (fun j hj => target dma (.inr (.inr (by omega))))
  have right := stored_bytes first (a := a + 5) (event.extract 5 64) c
    (fun j hj => target dma (.inr (.inr (by omega))))
  have phase := stored_field last (a := a + 4) (n := 1) owner c
    (fun j hj => target dma (.inr (.inr (by omega))))
  have result := (left.trans right).trans phase
  rw [x,y,event_addresses p] at result
  dsimp only
  rw [addr]
  exact result

theorem send_event (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AenqRegs cfg s.ram) :
    EventPhase s (NicBar.sendEvent s i) i := by
  rcases NicBar.sendEvent_cases s i regs with same | ⟨data,rest,pending,sz,ready,_,sent⟩
  · exact .inl same
  · rw [sent]
    let ev := ByteArray.mk data
    let up := NicBar.eventLink ev s.nic.ctrl.link
    have stores := event_stores s dma ev sz
      (field ev 4 1 / 2 * 2 + phase s.nic.ctrl.produced 16)
    exact .inr ⟨data,rest,up,pending,sz,ready,
      congrArg (fun d : Ena.Device => {d with ctrl := (drained s.nic up).ctrl}) stores.nic,
      stores.tx,stores.log⟩

theorem control_event (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (read : s.nic.ctrl.readRequest = none)
    (admin : s.nic.ctrl.adminTail = none) (groups : s.nic.ctrl.groups = 0)
    (regs : NicBar.AenqRegs cfg s.ram) :
    EventPhase s (serviceControl s i) i := by
  have rd : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,read]
  have aq : NicBar.adminPhase s i = s := by simp only [NicBar.adminPhase,admin]
  rw [NicBar.control_split,rd,aq,NicBar.eventSuffix,NicBar.offerEvent_disabled s i (.inl groups)]
  exact send_event s i dma regs

theorem Burst.aenq {p : Nat} {xs : List Nat}
    (h : Burst s t (.aenq p) xs) (start : Dma.aenqWrites s.journal = []) :
    (Dma.aenqWrites t.journal).map (fun x => x.addr.toNat) = xs ∧
    ∀ x ∈ Dma.aenqWrites t.journal, x.cause = .aenq p := by
  obtain ⟨ws,eq,addr,tag⟩ := h
  have all : Dma.aenqWrites ws = ws := by
    apply List.filter_eq_self.mpr
    intro x hx
    rw [tag x hx]
  have out : Dma.aenqWrites t.journal = ws := by
    rw [eq,Dma.aenqWrites,List.filter_append]
    change Dma.aenqWrites s.journal ++ Dma.aenqWrites ws = ws
    rw [start,all,List.nil_append]
  rw [out]
  exact ⟨addr,tag⟩

theorem EventPhase.result (h : EventPhase s t i) (start : Dma.aenqWrites s.journal = []) :
    EventStep s.nic t.nic i t.journal := by
  rcases h with rfl | ⟨ev,rest,up,pend,size,ready,dev,_,stores⟩
  · exact ⟨rfl,.inl ⟨rfl,rfl,rfl,start⟩⟩
  · rw [dev]
    exact ⟨rfl,.inr ⟨ev,rest,pend,size,ready,by change s.nic.ctrl.pendingEvents.tail = rest; rw [pend]; rfl,
      rfl,stores.aenq start⟩⟩

end Kernel.Proofs.Direct.DmaRun
