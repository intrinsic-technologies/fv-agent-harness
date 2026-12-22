import Kernel.Proofs.FamilyWait4FreshRow
import Kernel.Proofs.VisitWaitFreshAccess
import Kernel.Proofs.FamilyWait4SlotPhysical
import Kernel.Proofs.VisitReadFreshAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
open NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {i : Fin 16} {j n k l : Nat} {ip : Addr} {x y : View}

structure AtHandler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (i : Fin 16) (c : PlatformState) : Prop where
  world : valid w
  env : EnvValid c6iMetalLayout e
  ready : SlotModel.HighCert.Ready w e c
  kernel : SlotModel.KernelState c
  back : UserRun.TrapBacked c.cpu.external
  dev : Assembly.Device w e sig b l c
  reg : RunService.Registration e sig b l c
  pc : (view c).pc = 0x201c50
  sp : (view c).regs[4] = 0x123ff18
  caller : Inside Inputs ((view c).regs[7] + 0x2b4) 4
  word : memLoad (Direct.HighCert.mask w (view c)).ram 0x123ff18 64 = 0x200cae
  low : (memLoad (Direct.HighCert.mask w (view c)).ram 0x123ff18 64).toNat < 2^30
  proc : (view c).regs[7] = Transport.proc KernelLinkMap.pinned i
  layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view c)).ram
  tree : UserState.Tree (Direct.HighCert.mask w (view c)).ram i
  backed : UserRun.SlotBacked (Direct.HighCert.mask w (view c)).ram i
  present : Direct.Present (Direct.HighCert.mask w (view c)).ram

theorem handler (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c) (kp : SlotModel.Kept a c)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 24 0x200cae x)
    (mt : Matches x (view c)) :
    AtHandler w e sig b l i c := by
  have src := entry.src
  have hw := ent.selected.ready.world
  have fr : Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) a.cpu.external c.cpu.external :=
    toEntry fresh hd mt
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2
    (hist.map fun _ _ _ _ _ s => s.1.kernel)
  have ah : Frame (FreshKeep i) a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have boot := FreshKeep.tables ah
  have image : UserState.Image c.cpu.external := rd.image ent.selected.image boot
  have spY : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ip : (view c).pc = 0x201c50 := mt.pc.trans hd.pc
  have sp : (view c).regs[4] = 0x123ff18 := by
    rw [mt.regs]
    exact spY
  have word : memLoad (view c).ram 0x123ff18 64 = 0x200cae := by
    have w0 := hd.word
    rw [spY] at w0
    exact (mt.mem.load (by direct_bounds)).trans w0
  have proc : (view c).regs[7] = Transport.proc KernelLinkMap.pinned i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have sh := Direct.HighCert.Shadow.masked w (view c)
  have low (p : Addr) (hp : p.toNat < 2^32) : ¬ w.inPayload 3 p := fun key => by
    rw [payload_iff hw] at key
    omega
  have mfr (P : Addr → Prop) (hp : ∀ p, P p → p.toNat < 2^32) :
      Frame P (view c).ram (Direct.HighCert.mask w (view c)).ram :=
    fun p q => (sh.mem p (low p (hp p q))).symm
  have retw : memLoad (Direct.HighCert.mask w (view c)).ram 0x123ff18 64 = 0x200cae := by
    have g : Inside (fun p => p.toNat < 2^32) 0x123ff18 (64/8) :=
      ⟨by decide,by decide,fun _ _ hi => by simp only [BitVec.reduceToNat] at hi; omega⟩
    exact ((mfr _ fun _ h => h).load g).trans word
  have lowRet : (memLoad (Direct.HighCert.mask w (view c)).ram 0x123ff18 64).toNat < 2^30 := by
    rw [retw]; decide
  have caller : Inside Inputs ((view c).regs[7] + 0x2b4) 4 := by
    rw [proc]
    exact (Direct.ProcessRun.field_workspace i (off := 692) (n := 4)
      (by decide)).mono fun _ hp => .inl hp
  have layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view c)).ram :=
    io.data.frame (mfr _ fun p hp => by
      unfold Direct.UserMap.layoutArea Window at hp; omega)
  have tree : UserState.Tree (Direct.HighCert.mask w (view c)).ram i :=
    (image.slots i).frame (mfr _ fun p hp => by
      have := UserState.pages_area _ p hp
      unfold BootPT.area at this; omega)
  have backed : UserRun.SlotBacked (Direct.HighCert.mask w (view c)).ram i :=
    (io.slots i).frame fun p hit =>
      (sh.mem p fun key => (UserRun.fixed_away (i := i) hw (.inr (.inl key))).1 hit).symm
  have present : Direct.Present (Direct.HighCert.mask w (view c)).ram := fun p hp => by
    rw [← sh.mem p (Direct.outside_payload hw 3 p (.inr (.inr hp)))]
    exact rd.present p hp
  have mem := SlotModel.KernelChecked.memory (hist.map fun _ _ _ _ _ s => s.1.kernel)
    ent.selected.ready rd kp ent.selected.memory
  obtain ⟨devC,regC⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
  exact ⟨hw,call.env,SlotModel.HighCert.Ready.ofImage rd image dma,kc,mem.trap,devC,regC,
    ip,sp,caller,retw,lowRet,proc,layout,tree,backed,present⟩

def Result (w : InitialWorld) (i : Fin 16) (c : PlatformState) (y : View) : Prop :=
  ∃ z : View, SysTransition.WaitDone 0x123ff18 (Direct.HighCert.mask w (view c)) i z ∧
    Direct.HighCert.Shadow w z y

def BodyPost (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (c : PlatformState) : Resume.Post :=
  fun _ d => (True ∧ SlotModel.HighCert.TrapResult (fun _ => False) w e c (Result w i c) d) ∧
    Direct.SysTransition.kernelCode d.cpu.CS

theorem AtHandler.follow {Kc : Check} (p : AtHandler w e sig b l i c)
    (code : SysTransition.TrapCodeX (fun _ => False) (UserCopy.Bulk.slotStores true i)
      w e sig Kc n (view c) (Result w i c))
    (pause : ∀ {k a d o}, Trap.Interruption w e sig k a d o → Kc k a d o) :
    0 < n ∧ Resume.PlanCost e sig
      (SysTransition.CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (SysTransition.WithRx Kc)) n l c (BodyPost w e i c) := by
  refine ⟨?_,SysTransition.followCodeXK (i := l) code (Trap.handler p.env) p.ready
    (.inl p.kernel.segments) ⟨rfl,rfl,rfl,Frame.refl _⟩ (Frame.refl _)
    (UserCopy.Bulk.slotStores.protects p.world true i) Direct.HighCert.Policy.none trivial
    pause p.kernel.cs⟩
  rcases Nat.eq_zero_or_pos n with zero | pos
  · subst zero
    cases code with
    | done q =>
      obtain ⟨z,done,shz⟩ := q
      have zpc : z.pc = 0x201c50 := shz.pc.symm.trans p.pc
      rcases done with ⟨_,r⟩ | ⟨_,_,_,_,r,_⟩ | ⟨_,r,_⟩ <;>
      · have := r.pc
        rw [p.word,zpc] at this
        exact absurd this (by decide)
  exact pos

theorem AtHandler.service (p : AtHandler w e sig b l i c)
    (zero : i = 0) (hm : Direct.restricted w c.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some v → v = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (BodyTick w e sig b False i) m l c (BodyPost w e i c) := by
  have hw := p.world
  have safe := UserCopy.Bulk.slotStores.protects hw true i
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  have run : ∃ m, SysTransition.TrapCodeX (fun _ => False) (UserCopy.Bulk.slotStores true i)
      w e sig (SysTransition.WaitKcP False e sig) m (view c) (Result w i c) := by
    by_cases none : Kill.pidWord (view c).ram i = 1 ∧
        ∀ v : Fin 16, Kill.stateWord (view c).ram v ≠ 0 → Kill.parentWord (view c).ram v ≠ 1
    · obtain ⟨m,code⟩ := SysTransition.codeNoChildP (C := False) (D := fun _ => False)
        (e := e) (sig := sig) hw safe stack p.pc p.sp p.caller p.low p.proc none.2 none.1
      exact ⟨m,code.weaken fun _ ⟨z,r,sh⟩ => ⟨z,.inl ⟨false,r⟩,sh⟩⟩
    exact SysTransition.waitBodyP (C := False) hw safe stack p.pc p.sp p.caller p.low p.proc
      p.layout p.tree p.backed p.present (fun _ _ _ log => ⟨rfl,by
        obtain ⟨_,_,mapped,_⟩ := log
        exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) (fun f => f.elim)
  obtain ⟨m,code⟩ := run
  obtain ⟨pos,raw⟩ := p.follow code SysTransition.WaitKcP.pause
  have pair := SysTransition.waitTicksPairedP b raw hm root hw SysTransition.slotStores_dma
    (SysTransition.slotStores_nic hw)
  exact ⟨m,pos,(pair.map (Q := BodyTick w e sig b False i) fun _ _ _ _ _ hit =>
    ⟨hit.1,hit.2,fun ne => (ne zero).elim⟩).weaken fun out => out.1.2.2⟩

theorem AtHandler.other (p : AtHandler w e sig b l i c)
    (ne : i ≠ 0) (hm : Direct.restricted w c.cpu.external) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (BodyTick w e sig b True i) m l c (BodyPost w e i c) := by
  have hw := p.world
  have safe := UserCopy.Bulk.slotStores.protects hw true i
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  obtain ⟨m,code⟩ := SysTransition.waitBodySlot (e := e) (sig := sig) hw safe stack p.pc p.sp
    p.caller p.low p.proc p.layout p.tree p.backed p.present (fun _ _ _ log => ⟨rfl,by
      obtain ⟨_,_,mapped,_⟩ := log
      exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) (.inl ne)
  obtain ⟨pos,raw⟩ := p.follow code SysTransition.WaitKcS.pause
  have pair := SysTransition.waitTicksAtPairedS b raw hm hw SysTransition.slotStores_dma
    (SysTransition.slotStores_nic hw)
  exact ⟨m,pos,(pair.map (Q := BodyTick w e sig b True i) fun _ _ _ _ _ hit =>
    ⟨SysTransition.CodeCheck.dropWait hit.1,hit.2,
      fun _ => SysTransition.WaitKcS.slotEdge hit.1.1.2.1 trivial⟩).weaken fun out => out.1.2.2⟩

theorem AtHandler.body (p : AtHandler w e sig b l i c)
    (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (cut : AtCut VisitInvariant w e sig b j l c)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (kp : SlotModel.Kept a c) (hm : Direct.restricted w c.cpu.external)
    (req : i = 0 → Transport.request ProcessRun.lm pin (traceWith e sig b) j l
      (regRax (traceWith e sig b j).cpu).toNat) :
    PhysicalPlan VisitInvariant w e sig b (fun t d =>
      (∃ C, Span e sig (BodyTick w e sig b C i) l c t d) ∧
      l + 1 ≤ t ∧ BodyPost w e i c t d) l c := by
  have path : ∃ C m, 0 < m ∧ Resume.PlanCost e sig (BodyTick w e sig b C i) m l c
      (BodyPost w e i c) := by
    by_cases zero : i = 0
    · refine ⟨False,p.service zero hm ?_⟩
      intro v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    exact ⟨True,p.other zero hm⟩
  obtain ⟨C,m,pos,steps⟩ := path
  have plan := bodyPhysical entry cut p.dev p.reg req p.back steps.history
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro t d ⟨path,lo,post⟩
  exact ⟨⟨C,path⟩,by omega,post⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
