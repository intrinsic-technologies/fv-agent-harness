import Kernel.Proofs.ProcessRingsParkStep
import Kernel.Proofs.ProcessOutScheduleReadSpec
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutVectorFinish
import Kernel.Proofs.RunGuardFreshRead
import Kernel.Proofs.FamilyVectorIOFreshRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

namespace ScheduleProof.Read

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {i : Fin 16} {j l : Nat}

theorem freshSpan (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (cr : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (path : Span e sig (Tick w e sig (i ≠ 0) i) j a l c) :
    Span e sig (RunGuardCold.Fresh.Tick w e sig base) j a l c ∧
    Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) j a l c ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) := by
  have paired : Span e sig (ParkPaired w e sig base) j a l c := by
    suffices restricted w c.cpu.external ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
        Span e sig (ParkPaired w e sig base) j a l c from this.2.2
    refine path.fold (fun r y => restricted w y.cpu.external ∧
      y.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ Span e sig (ParkPaired w e sig base) j a r y)
      ⟨hm,cr,.zero _ _⟩ ?_
    rintro r d y o ⟨mem,root,prior⟩ edge ⟨raw,_⟩
    have hit := CodeCheck.dropSlot raw
    have sec := hit.1.1.1
    have read : ReadsAt e sig r d := by
      by_cases zero : i = 0
      · apply reads_service
        intro v act
        rw [(SlotModel.Kept.raise d (sig r)).root,root,Direct.Schedule.active_slot] at act
        exact (Option.some.inj act).symm.trans zero
      exact hit.1.2.1.2 zero
    have rich : ParkRich w e sig base r d y o :=
      ⟨⟨⟨sec.priv.1,hit.1.1.2,sec.run,sec.modelReplay mem,.inl sec.live.uart⟩,
        trap_guard_at sec read⟩,
        NonRow.parkStep sec hw
          (fun p v stored hp => hit.1.2.1.1.1 p v stored (NonRow.phys0 (NonRow.phys hp)))
          hit.2 hit.1.2.1.1.2
          slotStores_dma (slotStores_nic hw)⟩
    exact ⟨sec.retain mem,sec.kept.root.trans root,
      prior.snoc edge ⟨rich,CodeCheck.paired hit⟩⟩
  exact ⟨paired.map (fun _ _ _ _ _ s => .inr (.inr ⟨s.1.tick,s.2⟩)),
    path.map (fun _ _ _ _ _ s => s.1.1.1.1),
    ParkRich.mxcsr (paired.map fun _ _ _ _ _ s => s.1)⟩

theorem freshPreserves : Preserves e sig (Tick w e sig (i ≠ 0) i) j a :=
  Preserves.of_step fun _ hit => metadata (hit.2.2.1.mono fun _ hp => .inl hp)

end ScheduleProof.Read

theorem readRow (enter : Enter) (wide : WideReply) (reads : ScheduleProof.Read.ScalarPlan) :
    Row (fun r => r = 0) := by
  intro w e sig b j i n ip t ent call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 0 at nr
  rcases enter ent call nr (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,stk,res,fs,arg,code,_⟩ := readEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := reads (C := i ≠ 0) (sig := sig) (j := l)
    call.env ready seg id cr stk res fs arg (by decide) code
  have cv := cov.mono (Nat.le_of_lt hl)
  rcases toPoint rfl cv (Nat.le_of_lt hl) plan.history.toPrefix ScheduleProof.Read.freshPreserves with
    done | ⟨r,_,hi,after,path,len,post,cc⟩
  · exact .inl (before.trans done)
  obtain ⟨ticks,secure,mx⟩ := ScheduleProof.Read.freshSpan b rd.world hm
    (kp.root.trans src.selected.root) path
  have rp := readFinish ent.src call pre src hist rd kc kp dk fresh hd mt ticks secure mx post cc
  have raw : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq nr
  exact writeReply wide ent call rp (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide)
    (by omega) (Nat.le_of_lt hi) (before.trans after)

theorem readvRow (enter : Enter) (wide : WideReply) (reads : ScheduleProof.Read.VectorPlan) :
    Row (fun r => r = 2) := by
  intro w e sig b j i n ip t ent call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 2 at nr
  rcases enter ent call nr (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,env,fs,pool,_,code⟩ :=
    readvFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := reads (C := i ≠ 0) (sig := sig) (j := l)
    call.env cr env id ready seg fs pool code
  have cv := cov.mono (Nat.le_of_lt hl)
  rcases toPoint rfl cv (Nat.le_of_lt hl) plan.history.toPrefix ScheduleProof.Read.freshPreserves with
    done | ⟨r,_,hi,after,path,len,post,cc⟩
  · exact .inl (before.trans done)
  obtain ⟨ticks,secure,mx⟩ := ScheduleProof.Read.freshSpan b rd.world hm
    (kp.root.trans src.selected.root) path
  have rp := finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (readvEndAt kc ticks secure mx post cc)
  have raw : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq nr
  exact writeReply wide ent call rp (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide)
    (by omega) (Nat.le_of_lt hi) (before.trans after)

end Kernel.Proofs.Direct.ProcessOutside
