import Kernel.Proofs.Direct
import Kernel.Proofs.Image
import Kernel.Proofs.Initial

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
variable {sig : SignalSchedule} {k : Nat} {m : Ram}

theorem ena_replay (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (rx : Option ByteArray) (u : Ena.Input) :
    let io := Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d m u
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram rx u
    Ena.replayWrites m (Kernel.Proofs.Checked.Ena.deviceJournal cfg d m rx u) = out.ram := by
  let io := Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d m u
  let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram rx u
  change Ena.replayWrites m (io.journal ++ out.journal) = out.ram
  unfold Ena.replayWrites
  rw [List.foldl_append]
  change Ena.replayWrites (Ena.replayWrites m io.journal) out.journal = _
  rw [show Ena.replayWrites m io.journal = io.ram from io.replayed]
  exact out.replayed

theorem ena_frame (cfg : Ena.Config) (d : Ena.Device) (r : Ram) (rx : Option ByteArray)
    (u : Ena.Input) :
    let io := Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d r u
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram rx u
    Frame (fun p => ¬ cfg.deviceWritable p) r out.ram := by
  let io := Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d r u
  let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram rx u
  change Frame (fun p => ¬ cfg.deviceWritable p) r out.ram
  intro p hp
  exact (out.owned p hp).trans (io.owned p hp)

theorem cpu_retirement (h : Kernel.Proofs.Checked.Platform.step e b = .next c o) :
    ∃ t : BusCpu, BusStep e b t ∧
      retiredMemory e b = some t.external.ram ∧
      storesAt e b = t.external.storesRev.reverse ∧
      o.uartWrites = t.external.writesRev.reverse ∧
      o.deviceJournal = Kernel.Proofs.Checked.Platform.deviceJournal e b t.external.ram ∧
      Ena.replayWrites t.external.ram o.deviceJournal = c.cpu.external ∧
      Frame (fun p => ¬ b.nic.cfg.deviceWritable p) t.external.ram c.cpu.external ∧
      c.cpu = { t with external := c.cpu.external } := by
  obtain ⟨t,ht,rfl,rfl⟩ := retired_iff.mp h
  refine ⟨t,ht,ht.ram,ht.stores,rfl,rfl,?_,?_,rfl⟩
  · exact ena_replay b.nic.cfg b.nic.dev t.external.ram (e.rxFrames b.stepNum)
      (e.nicInput b.stepNum)
  · exact ena_frame b.nic.cfg b.nic.dev t.external.ram (e.rxFrames b.stepNum)
      (e.nicInput b.stepNum)

theorem device_frame (h : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (ret : retiredMemory e b = some m) :
    Frame (fun p => ¬ b.nic.cfg.writable p) m c.cpu.external := by
  obtain ⟨t,_,ht,_,_,_,_,frame,_⟩ := cpu_retirement h
  have he := Option.some.inj (ret.symm.trans ht)
  rw [he]
  exact frame

theorem device_frame_on {P : Addr → Prop} (h : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (ret : retiredMemory e b = some m)
    (cfg : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (sep : ∀ p, P p → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Frame P m c.cpu.external := by
  apply (device_frame h ret).mono
  intro p hp ha
  unfold Ena.Config.writable Ena.Config.bar0Range at ha
  rw [cfg,bar] at ha
  exact sep p hp ha

theorem im_disjoint (hw : valid w) (p : Addr) (hp : imm p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  unfold imm inText inRO at hp
  omega

theorem key_disjoint (hw : valid w) (p : Addr) (hp : w.inPayload 3 p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  have := (payload_iff hw _ _).mp hp
  omega

theorem raised_fields (s : Option AsyncSignal) (b : PlatformState) :
    let r := raiseSignal s b
    r.nic = b.nic ∧ r.tsc = b.tsc ∧ r.stepNum = b.stepNum ∧ r.rxCursor = b.rxCursor ∧
    r.cpu.external = b.cpu.external ∧ r.cpu.RIP = b.cpu.RIP ∧ r.cpu.CPL = b.cpu.CPL ∧
    r.cpu.CR3 = b.cpu.CR3 ∧ r.cpu.Event_Blocked = b.cpu.Event_Blocked ∧
    r.cpu.RFLAGS = b.cpu.RFLAGS := by
  rcases s with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exact_span (s : BoundarySafety e sig b) (hc : CoveredPrefix e sig b k) :
    Span e sig (fun _ _ _ _ => True) 0 b k (traceWith e sig b k) := by
  induction k with
  | zero => exact .zero _ _
  | succ k ih =>
    exact .snoc (ih (hc.mono (Nat.le_succ k))) (next_actual (next_of_coverage s k hc)) trivial

theorem trace_clock [NetworkConfig] (hb : Booted pin w e b) (s : BoundarySafety e sig b)
    (hc : CoveredPrefix e sig b k) :
    let c := traceWith e sig b k
    c.stepNum = k ∧ c.tsc = e.clock.sample k ∧ c.nic.cfg = b.nic.cfg ∧
    c.rxCursor = (prefixEvents (fun j => (obsWith e sig b j).rxFrames) k).length := by
  have init := entry hb
  induction k with
  | zero => exact ⟨init.step,init.ticks,rfl,init.cursor⟩
  | succ k ih =>
    obtain ⟨hn,ts,cfg,cur⟩ := ih (hc.mono (Nat.le_succ k))
    have edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
        (obsWith e sig b k) := next_actual (next_of_coverage s k hc)
    obtain ⟨hstep,ht⟩ := edge.clock hn ts
    refine ⟨hstep,ht,edge.timing.2.2.1.trans cfg,?_⟩
    rw [edge.timing.2.2.2,cur]
    simp [prefixEvents, List.range_succ]

end Kernel.Proofs.Direct
