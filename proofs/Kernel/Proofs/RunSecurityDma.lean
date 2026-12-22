import Kernel.Proofs.RunSecurityBus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunSecurity
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a d : PlatformState}
variable {t u : BusCpu} {k : Nat} {i : Fin 16} {p : Addr} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem nic_bound (hw : valid w) (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) := by
  unfold NicMemory at hp
  rw [nic_addr hw] at hp
  exact hp

omit [Kernel.Proofs.NetworkConfig] in
theorem nic_outside_slot (hw : valid w) (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (i : Fin 16) :
    ¬ (c6iMetalLayout.slotRange i).contains p := by
  have h := nic_bound hw hp
  have lo := (c6iMetalLayout_slotBounds i).1
  intro hin
  have hbase : (c6iMetalLayout.slotRange i).base.toNat ≤ p.toNat := hin.1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tables_disjoint (hw : valid w) (p : Addr) (hp : OtherSlotsPageTables Kernel.Spec.PinnedKernel.pinnedKernel i p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  obtain ⟨j,_,range⟩ := hp
  have bounds := c6iMetalLayout_slotTables.2.2.2.2.1 j
  change 0x1a00000 ≤ (c6iMetalLayout.slotPml4 j).toNat ∧
    (c6iMetalLayout.slotPml4 j).toNat + slotPtStride ≤ 0x2090000 at bounds
  change (c6iMetalLayout.slotPml4 j).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotPml4 j).toNat + slotPtStride at range
  intro hn
  have h := nic_bound hw hn
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem hidden_disjoint (hw : valid w) (p : Addr) (hp : HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  rcases hp with hp | hp
  · intro hn
    have h := nic_bound hw hn
    rcases hp with code | stack | pool | ⟨j,_,slot⟩
    · have hi : p.toNat < 0x1200000 := code.2
      omega
    · have hi : p.toNat < 0x1600000 := stack.1.2
      omega
    · have lo : 0x100000000 ≤ p.toNat := pool.1
      omega
    · exact nic_outside_slot hw hn j slot
  · exact tables_disjoint hw p hp

omit [Kernel.Proofs.NetworkConfig] in
theorem nic_unmapped (hw : valid w) (maps : ∀ slot, userMappingsConfined a slot)
    (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : dmaAddressUnmapped a.cpu.external p := by
  intro slot i j k l
  have h := maps slot i j k l
  have bound := nic_bound hw hp
  have hs := (c6iMetalLayout_slotBounds slot).1
  cases hwlk : walkUserIndices a.cpu.external (c6iMetalLayout.slotPml4 slot) i j k l with
  | error err => rw [hwlk] at h; exact False.elim h
  | ok leaf =>
    cases leaf with
    | none => trivial
    | some leaf =>
      cases leaf with
      | page1G => rw [hwlk] at h; exact False.elim h
      | page4K base _ =>
        rw [hwlk] at h
        have lo : (c6iMetalLayout.slotRange slot).base.toNat ≤ base.toNat := h.1.2.1
        change ¬ base.toNat / 4096 = p.toNat / 4096
        omega
      | page2M base _ =>
        rw [hwlk] at h
        have lo : (c6iMetalLayout.slotRange slot).base.toNat + userWindowSize ≤ base.toNat :=
          h.1.2.1
        change ¬ base.toNat / 2^21 = p.toNat / 2^21
        omega

structure JournalLaw (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop where
  owned : ∀ x ∈ Kernel.Proofs.Checked.Platform.scheduledWrites e a, NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w x.addr
  unmapped : ∀ x ∈ Kernel.Proofs.Checked.Platform.scheduledWrites e a, dmaAddressUnmapped a.cpu.external x.addr
  receive : ∀ x ∈ Kernel.Proofs.Checked.Platform.scheduledWrites e a,
    Dma.receiveWrite a.nic.dev (service e a a.cpu.external).nic.dev x
  admin : Kernel.Proofs.Checked.Dma.adminReply KernelLinkMap.pinned s o k a.nic.dev
    (service e a a.cpu.external).nic.dev (e.nicInput a.stepNum) (Kernel.Proofs.Checked.Platform.scheduledWrites e a)
  residual : Dma.aenqResidual a.nic.dev
    (service e a a.cpu.external).nic.dev (e.nicInput a.stepNum) (Kernel.Proofs.Checked.Platform.scheduledWrites e a)
  tx : Kernel.Proofs.Checked.Dma.txCompletion KernelLinkMap.pinned pin w s o k a.nic.dev
    (service e a a.cpu.external).nic.dev (Kernel.Proofs.Checked.Platform.scheduledWrites e a)

omit [Kernel.Proofs.NetworkConfig] in
theorem LocalService.retired (dev : LocalService w e a a.cpu.external)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external m) :
    service e a a.cpu.external = service e a m :=
  dev m fun p hp => (cpu p hp).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem LocalService.transfer (dev : LocalService w e a a.cpu.external)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external m) : LocalService w e a m := by
  intro n hn
  exact (dev.retired cpu).symm.trans (dev n fun p hp => (cpu p hp).symm.trans (hn p hp))

theorem scheduled (hw : valid w) (ht : BusStep e (steppedWith e sig b k) t)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (steppedWith e sig b k).cpu.external t.external.ram)
    (dev : LocalService w e (steppedWith e sig b k) (steppedWith e sig b k).cpu.external)
    (law : JournalLaw w e (steppedWith e sig b k) (traceWith e sig b) (obsWith e sig b) k) :
    Kernel.Proofs.Checked.Dma.stepConfined KernelLinkMap.pinned pin w e sig b k := by
  let a := steppedWith e sig b k
  have eq := dev.retired cpu
  have journal : Kernel.Proofs.Checked.Platform.deviceJournal e a t.external.ram = Kernel.Proofs.Checked.Platform.scheduledWrites e a :=
    congrArg ServiceResult.journal eq.symm
  obtain ⟨state,obs,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) ht.retire
  have nic : (traceWith e sig b (k+1)).nic = (service e a a.cpu.external).nic := by
    rw [state]
    exact congrArg ServiceResult.nic eq.symm
  refine ⟨?_,t.external.ram,ht.ram,cpu,journal,?_,?_,?_,?_,?_,?_⟩
  · rw [nic]
    rfl
  · rw [obs]
    exact journal
  · rw [state,service_ram]
    exact congrArg (Ena.replayWrites t.external.ram) journal
  · intro x hx
    have own := law.owned x hx
    refine ⟨own,law.unmapped x hx,nic_outside_slot hw own,?_⟩
    rw [nic]
    exact law.receive x hx
  · rw [nic]
    exact law.admin
  · rw [nic]
    exact law.residual
  · rw [nic]
    exact law.tx

def outsideWrites (r : PhysRange) (ws : List Ena.DmaWrite) : List Ena.DmaWrite :=
  ws.filter fun x => decide (¬ r.contains x.addr)

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_outside (r : PhysRange) (ws : List Ena.DmaWrite)
    (h : AgreeOutside r.contains m n) :
    AgreeOutside r.contains (Ena.replayWrites m ws)
      (Ena.replayWrites n (outsideWrites r ws)) := by
  induction ws generalizing m n with
  | nil => exact h
  | cons x xs ih =>
    by_cases hx : r.contains x.addr
    · have step : AgreeOutside r.contains (PhysicalMemory.write m x.addr x.value) n := by
        intro p hp
        have ne : x.addr ≠ p := fun he => hp (he ▸ hx)
        change peek _ _ = peek _ _
        rw [peek_write,ite_eq_right ne]
        exact h p hp
      have drop : outsideWrites r (x :: xs) = outsideWrites r xs := by
        simp [outsideWrites,hx]
      rw [drop]
      exact ih step
    · have keep : outsideWrites r (x :: xs) = x :: outsideWrites r xs := by
        simp [outsideWrites,hx]
      rw [keep]
      exact ih (replay_agree [x] h)

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_filtered {r : PhysRange} {xs ys : List Ena.DmaWrite}
    (h : AgreeOutside r.contains m n) (eq : outsideWrites r xs = outsideWrites r ys) :
    AgreeOutside r.contains (Ena.replayWrites m xs) (Ena.replayWrites n ys) := by
  have left := replay_outside r xs h
  have right := replay_outside r ys (m := n) (n := n) (fun _ _ => rfl)
  rw [eq] at left
  exact fun p hp => (left p hp).trans (right p hp).symm

structure DmaOutputs (s s' : ServiceResult) : Prop where
  mmio : s.mmio = s'.mmio
  tx : s.tx = s'.tx
  outside : outsideWrites c6iMetalLayout.nicDma s.journal = outsideWrites c6iMetalLayout.nicDma s'.journal

omit [Kernel.Proofs.NetworkConfig] in
theorem complete_dma (h : StatesAgreeOutside c6iMetalLayout.nicDma.contains a d)
    (cpu : BusAgree c6iMetalLayout.nicDma.contains t u)
    (dev : DmaOutputs (service e a t.external.ram) (service e d u.external.ram)) :
    let c := (complete e a t).1
    let c' := (complete e d u).1
    SameOutputs (complete e a t).2 (complete e d u).2 ∧
    c.stepNum = c'.stepNum ∧ c.tsc = c'.tsc ∧
    { c.cpu with external := c'.cpu.external } = c'.cpu ∧
    AgreeOutside c6iMetalLayout.nicDma.contains c.cpu.external c'.cpu.external := by
  have eff := effects_eq h cpu (service e a t.external.ram)
  have reads := congrArg StepObs.portReads eff
  have writes := congrArg StepObs.portWrites eff
  have uart := congrArg StepObs.uartWrites eff
  refine ⟨⟨reads,writes,dev.mmio,dev.tx,uart⟩,congrArg Nat.succ h.2.1,?_,registers cpu e a d,?_⟩
  · change tscAfter e a 1 = tscAfter e d 1
    unfold tscAfter
    rw [h.2.1,h.2.2.1]
  · rw [service_ram,service_ram]
    exact replay_filtered cpu.ram dev.outside

end Kernel.Proofs.Direct.RunSecurity
