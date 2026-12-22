import Kernel.Proofs.FamilyVmPhysTick
import Kernel.Proofs.FamilyVmPhysMapVisit
import Kernel.Proofs.FamilyVmPhysJournalMmap
import Kernel.Proofs.FamilyVmGrowAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat kept brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent LivePage MapCaller LayoutWords layoutArea offMap bottom
  countAddr count_nat Small)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
open SlotModel.UserAlloc.Brk (oldTop newTop stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {x : View}

def PGrowTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) : Check := fun t a d o =>
  PLog w e sig t a d o ∨ PHist w e sig t a d o ∨ ∃ va, Selected.MapPhysTickS w e sig model s va t a d o

def PGrowDone (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (x : View) (k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  Span e sig (PGrowTick w e sig model s) k b l c ∧ k ≤ l ∧ Selected w e s c ∧ Kept b c ∧
    DataKept b c ∧ FlowCert.DmaBacked c.cpu.external ∧ restricted w c.cpu.external ∧
    GrowInv s x c.cpu.external ∧ GrowAt s x (view c)

section
variable {E j k : Nat} {b : PlatformState}

theorem pgrowLast (he : EnvValid c6iMetalLayout e) (top : newTop x = cursor4K E) (ge : E ≤ j+1)
    (hj : j+1 ≤ 16384) (head : GrowHead s x (cursor4K j) (view b)) (g : GrowInv s x b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external)
    (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (PGrowTick w e sig model s) 8 k b (PGrowDone w e sig model s x k b) := by
  have seg := prunSel (k := k) (sig := sig) he sel
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.growLeave head top ge hj))
    (fun z c q mt ready => imageVia sel.image (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t) ready)
  refine (seg.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inl h).weaken ?_
  rintro l c ⟨log,len,selc,kc,dc,z,q,mt⟩
  have f : Frame Inputs b.cpu.external c.cpu.external := by
    have t := mt.mem
    rw [q.ram] at t
    exact t
  refine ⟨log.map fun _ _ _ _ _ h => .inl h,by omega,selc,kc,dc,pdmaSpan log dma,
    prestrictedSpan log mem,g.transfer f,?_,?_,?_,?_⟩
  · rw [mt.pc]; exact q.pc
  · rw [mt.regs]; exact q.sp
  · rw [mt.regs]; exact q.proc
  · rw [mt.regs]; exact q.arg.trans g.saved

def PGrowNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (x : View) (j k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  Span e sig (PGrowTick w e sig model s) k b l c ∧ k ≤ l ∧ Selected w e s c ∧ Kept b c ∧
    DataKept b c ∧ FlowCert.DmaBacked c.cpu.external ∧ restricted w c.cpu.external ∧
    GrowInv s x c.cpu.external ∧ GrowHead s x (cursor4K (j+1)) (view c)

theorem pgrowStep (he : EnvValid c6iMetalLayout e) (hw : valid w) (top : newTop x = cursor4K E)
    (hE : E ≤ 16384) (lt : j+1 < E)
    (head : GrowHead s x (cursor4K j) (view b)) (g : GrowInv s x b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external)
    (mem : restricted w b.cpu.external) :
    ∃ m, Resume.PlanCost e sig (PGrowTick w e sig model s) m k b
      (PGrowNext w e sig model s x j k b) := by
  have hj : j+1 < 16384 := by omega
  have seg := prunSel (k := k) (sig := sig) he sel
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.growNext head top lt hE))
    (fun z c q mt ready => imageVia sel.image ((stackTables 0x20112b).trans (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
    (S := fun _ => PGrowNext w e sig model s x j k b)
    (seg.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inl h) (fun {l c} post => by
      obtain ⟨log1,len1,selc,kc,dc,z,q,mt⟩ := post
      have memc := prestrictedSpan log1 mem
      have dmac := pdmaSpan log1 dma
      have fc : Frame Inputs (memStore b.cpu.external 0x123fed8 (0x20112b : Addr)) c.cpu.external := by
        have t := mt.mem
        rw [q.ram] at t
        exact t
      have gc : GrowInv s x c.cpu.external := (g.push 0x20112b).transfer fc
      have caller : MapCaller s (cursor4K (j+1)) 0x123fed8 0x20112b (view c) := by
        refine ⟨⟨⟨?_,?_,by decide,by decide,?_,by decide,gc.layout,selc.image.slots s⟩,?_,?_,by decide,
          selc.memory.slots s⟩,SlotModel.UserAlloc.smallCursor hj,?_⟩
        · rw [mt.regs]; exact q.arg
        · rw [mt.regs]; exact q.sp
        · exact (fc.load (stackInside (by decide) (by decide))).trans (word64_at _ _ _)
        · rw [mt.pc]; exact q.pc
        · rw [mt.regs]; exact q.di
        · rw [cursor4K_nat (by omega)]; omega
      have map := selc.mapCheckedPhysS (model := model) (k := l) (sig := sig) he dmac caller memc
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed
        (S := fun _ => PGrowNext w e sig model s x j k b)
        (map.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inr (.inr ⟨_,h⟩)) (fun {l2 d} post2 => by
          obtain ⟨span2,len2,memd,_,_,_,seld,dmad,kd,dd,live⟩ := post2
          have gd : GrowInv s x d.cpu.external := gc.mapped hw hj live.frame live.layout
          have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7,8]) : (view d).regs[r] = z.regs[r] := by
            rw [live.regs r hr no,mt.regs]
          have regs : GrowRegs s x (view d) :=
            ⟨(keep 5 (by decide) (by decide)).trans q.bp,(keep 3 (by decide) (by decide)).trans q.proc,
              (keep 14 (by decide) (by decide)).trans q.future,(keep 15 (by decide) (by decide)).trans q.prior⟩
          have back := Registry.PC.PhysicalJournal.Checked.Vm.growBack (s := s) (x := x) live.pc
            (by rw [live.sp]; decide) live.result regs ((keep 12 (by decide) (by decide)).trans (q.loop rfl))
          have seg3 := prunSel (k := l2) (sig := sig) he seld (PRun.cert s back)
            (fun z' c' q' mt' ready => imageVia seld.image (by
              have t := matchTables mt'
              rw [q'.2] at t
              exact t) ready)
          refine ⟨_,(seg3.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inl h).weaken ?_⟩
          rintro l3 c3 ⟨log3,len3,sel3,k3,d3,z3,q3,mt3⟩
          have f3 : Frame Inputs d.cpu.external c3.cpu.external := by
            have t := mt3.mem
            rw [q3.2] at t
            exact t
          exact ⟨((log1.map fun _ _ _ _ _ h => .inl h).trans
              ((span2.map fun _ _ _ _ _ h => .inr (.inr ⟨_,h⟩)).trans (log3.map fun _ _ _ _ _ h => .inl h))),
            by omega,sel3,kc.trans (kd.trans k3),dc.trans (dd.trans d3),pdmaSpan log3 dmad,
            prestrictedSpan log3 memd,gd.transfer f3,q3.1.matches mt3⟩)
      exact ⟨_,total2⟩)
  exact ⟨_,total⟩

theorem pgrowLoop (he : EnvValid c6iMetalLayout e) (hw : valid w) (top : newTop x = cursor4K E)
    (hE : E ≤ 16384) :
    ∀ (r j : Nat) {k : Nat} {b : PlatformState}, E - (j+1) = r → j+1 ≤ E →
      GrowHead s x (cursor4K j) (view b) → GrowInv s x b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PGrowTick w e sig model s) m k b (PGrowDone w e sig model s x k b) := by
  intro r
  induction r with
  | zero =>
    intro j k b left le head g sel dma mem
    exact ⟨8,pgrowLast he top (by omega) (by omega) head g sel dma mem⟩
  | succ r ih =>
    intro j k b left le head g sel dma mem
    obtain ⟨m1,first⟩ := pgrowStep (model := model) (k := k) (sig := sig) he hw top hE (by omega)
      head g sel dma mem
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PGrowDone w e sig model s x k b)
      first (fun {l c} post => by
        obtain ⟨span1,len1,selc,kc,dc,dmac,memc,gc,hc⟩ := post
        obtain ⟨m2,rest⟩ := ih (j+1) (k := l) (b := c) (by omega) (by omega) hc gc selc dmac memc
        refine ⟨m2,rest.weaken ?_⟩
        rintro l2 d ⟨span2,len2,seld,kd,dd,dmad,memd,gd,at2⟩
        exact ⟨span1.trans span2,by omega,seld,kc.trans kd,dc.trans dd,dmad,memd,gd,at2⟩)
    exact ⟨_,total⟩
end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
