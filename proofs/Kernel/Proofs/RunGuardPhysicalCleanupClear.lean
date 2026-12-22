import Kernel.Proofs.RunGuardPhysicalCleanupOwner
import Kernel.Proofs.RunGuardPhysicalScanPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.NetRun (BudgetBytes)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {o : StepObs}

def ClearBytes (p : Addr) : Prop :=
  Registry.PC.Journal.kept p ∨ Window 0x20d1f4 4 p ∨ clockBytes p ∨
    BudgetBytes p ∨ Window 0x62a9e0 2 p

omit [Kernel.Proofs.NetworkConfig] in
theorem ClearBytes.input {p : Addr} (h : ClearBytes p) : Direct.Inputs p :=
  h.elim Registry.PC.Journal.kept_input (fun other => PassiveBytes.input (.inr other))

omit [Kernel.Proofs.NetworkConfig] in
theorem clearStore : Avoids ClearBytes (Write.store 0x20d1f0 0xffffffff#32).journal := by
  have base := Registry.PC.Journal.lowWord (a := 0x20d1f0) (by decide) (by decide) 0xffffffff#32
  refine .store base.1 ?_ (by decide)
  intro p hp hit
  rcases hit with (⟨j,h⟩ | ⟨j,h⟩ | h) | rest
  · unfold Window at hp h
    simp only [BitVec.reduceToNat] at hp
    omega
  · unfold Window at hp h
    simp only [BitVec.reduceToNat] at hp
    omega
  · unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    omega
  · unfold clockBytes BudgetBytes Window at rest
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    omega

structure ClearTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  detail : ScanLog.TrapTick ClearBytes w e sig k a c o
  action : (Trap.Interruption w e sig k a c o ∧ Frame Direct.Inputs a.cpu.external c.cpu.external) ∨
    (a.cpu.RIP = 0x200fed ∧
      storesAt e (raiseSignal (sig k) a) = (Write.store 0x20d1f0 0xffffffff#32).journal ∧
      Frame Direct.Inputs (memStore a.cpu.external 0x20d1f0 0xffffffff#32) c.cpu.external)

theorem ClearTick.rich (h : ClearTick w e sig k b c o) : RichStep w e sig k b c o := by
  obtain ⟨⟨step,before,frame⟩,ctrl⟩ := h.detail.control.1.1
  exact ⟨⟨⟨step,ctrl⟩,frame.mono (fun _ hp => .inl hp),before⟩,h.detail.control.2⟩

theorem clearOnce (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) :
    Resume.PlanCost e sig (ClearTick w e sig) 1 k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Direct.Matches ⟨0x200ff7,b.cpu.GPR,(view b).flags,
          memStore b.cpu.external 0x20d1f0 0xffffffff#32⟩ (view c)) := by
  let x : View := {view b with pc := 0x200fed}
  have start : Direct.Matches x (view b) := ⟨pc,rfl,rfl,.refl _⟩
  have fixed : ∀ p, ClearBytes p → Resume.StableByte w p :=
    fun _ hp => Direct.Inputs.stable h.ready.world hp.input
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Direct.Matches x (view a))
    ⟨h.ready,h.memory.trap,h.seg,.refl _,.refl _,.refl _,start⟩ ?_ ?_
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ blocked
    have hz := ha.raise (sig t)
    have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    have ip : a.cpu.RIP = 0x200fed := ma.pc
    obtain ⟨guard',eq⟩ := ip200fed.stable ma SlotModel.currentSlot
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      Trap.ordinary (op := Form.legacyStoreImm32 (.rip 0xc1f9) 0xffffffff) ha ba clear
        (ip.symm ▸ Trap.Site.ofSlot ip200fed) guard'
    have same := ret.mxcsrOf Registry.PC.Mx.unchanged
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ ip200fed.bytes.1,ha.masked⟩
    have log : storesAt e (raiseSignal (sig t) a) = (Write.store 0x20d1f0 0xffffffff#32).journal :=
      issue.log
    have logSafe : Avoids ClearBytes (storesAt e (raiseSignal (sig t) a)) := log.symm ▸ clearStore
    refine ⟨c,o,edge,⟨⟨⟨⟨⟨⟨.inr ⟨_,ret⟩,issue.guarded svc fixed clearStore⟩,ctrl⟩,same⟩,
      ?_⟩,?_,.inr logSafe⟩,.inr ⟨ip,log,res.ordinary.mem⟩⟩,
      ⟨post,after,ret.segments sa,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        ⟨res.pc,res.regs,res.flags,
          (ma.mem.storeBoth 0x20d1f0 0xffffffff#32).trans res.ordinary.mem⟩⟩,carry⟩
    · unfold Registry.PC.skip
      rw [ip]
      decide
    · rw [ip]
      decide
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x200fed := ma.pc
    have text : inText a.cpu.RIP := ip.symm ▸ ip200fed.bytes.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have enter := Trap.Interruption.enter p
    have leave := Trap.Interruption.leave p
    have inputs : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
      fun _ hp => Direct.Inputs.stable ha.world hp
    refine ⟨_,c,p.trip.detour ?_ ?_,
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView.ordinary⟩,p.consumes⟩
    · refine ⟨⟨⟨⟨⟨enter.guarded fixed,⟨fun _ => text,ha.masked⟩⟩,enter.mxcsr⟩,?_⟩,
        ?_,.inl enter⟩,.inl ⟨enter,enter.stable.mono inputs⟩⟩
      · unfold Registry.PC.skip
        rw [ip]
        decide
      · rw [ip]
        decide
    · refine ⟨⟨⟨⟨⟨leave.guarded fixed,FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,
        ?_,.inl leave⟩,.inl ⟨leave,leave.stable.mono inputs⟩⟩
      · unfold Registry.PC.skip
        rw [p.trip.delivery.rip]
        decide
      · rw [p.trip.delivery.rip]
        decide

theorem clearPlan (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) (root : b.cpu.CR3 = c6iMetalLayout.kernelPml4) :
    Resume.PlanCost e sig (ClearTick w e sig) 1 k b (fun _ c => Cleared w e b c) := by
  apply (clearOnce (k := k) (sig := sig) he h pc).history.weaken
  rintro l c ⟨path,_,ready,back,seg,keep,data,cache,mt⟩
  have frame : Frame Direct.Inputs (memStore b.cpu.external 0x20d1f0 0xffffffff#32)
      c.cpu.external := mt.mem
  have tables := (clear_tables b.cpu.external).trans
    (frame.mono fun _ hp => Direct.Inputs.tables hp)
  have checked := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.rich.1.1.1
  exact ⟨h.ordinary checked ready back seg keep data tables,mt.pc,keep.root.trans root,
    mt.regs,data,cache,frame⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
