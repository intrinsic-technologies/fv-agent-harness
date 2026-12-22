import Kernel.Proofs.ChildBirthFork
import Kernel.Proofs.FamilyForkTameFiles
import Kernel.Proofs.AssemblyFreeRole
import Kernel.Proofs.AssemblyServiceParent
import Kernel.Proofs.ScheduleRunParkEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter pidOf PidRun)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects GuardedUpdate VisitInvariant ServiceParent)
open Kernel.Proofs.Direct.RunGuardCold (ParkEndpoint ParkSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {j k l initial : Nat} {a b d : PlatformState} {o : StepObs} {rs : Regs}

theorem CopyTameTick.roleFrame (h : CopyTameTick w e sig b p c k a d o) (hw : valid w) :
    Frame RoleBytes a.cpu.external d.cpu.external :=
  ForkLog.roles h.1 hw fun _ hit => .inl (.inl (.inl hit))

theorem CopyTameTick.visitEffects
    (h : CopyTameTick w e sig b p c k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b) (pn : p ≠ 0) (dz : c ≠ 0) :
    PassiveEffects VisitInvariant w e sig b k := by
  have step := h.chosen hb.1 (pidCounter (traceWith e sig b k))
  have clock := (step.passive hb rfl pn dz).clock
  have roles := h.roleFrame hb.1
  have counter := h.2.2.2.2.2.2.2
  exact ⟨step.passiveSite hb pn dz,clock,roles,counter,
    VisitInvariant.ordinary hb step.secure.kernel.edge step.cpu step.strong.1.2
      step.secure.kernel.priv.2 roles counter clock⟩

theorem chosenSurvives (path : Span e sig (SuccessTameTick w e sig b p c initial)
    j (traceWith e sig b j) k (traceWith e sig b k)) :
    ChildSurvives (traceWith e sig b) c j k := by
  let s := traceWith e sig b
  refine (path.fold (fun t x => s t = x ∧ ChildSurvives s c j t)
    ⟨rfl,fun r lo hi old => (show r = j by omega) ▸ old⟩ ?_).2
  rintro t x y obs ⟨eq,past⟩ edge tick
  subst x
  have dst : s (t+1) = y := (next_trace (b₀ := b) (sig := sig) (k := t) edge).1
  refine ⟨dst,past.step (initial := initial) ?_⟩
  rw [dst]
  exact tick.pid

theorem chosenCaller (hw : valid w) (diff : p ≠ c)
    (run : memLoad (traceWith e sig b j).cpu.external (fieldAddr p 688) 32 = 1)
    (entry : PidRun (traceWith e sig b) j)
    (path : Span e sig (SuccessTameTick w e sig b p c initial) j (traceWith e sig b j) k a) :
    Kill.stateWord a.cpu.external p = 1 ∧
    (Kill.pidWord a.cpu.external p).toNat < pidCounter (traceWith e sig b j) := by
  have live : field (traceWith e sig b j) p lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((field_load _ p (off := 688) (by decide)).symm.trans run)
  refine ⟨(chosenOtherState hw diff path).trans run,?_⟩
  apply path.fold (fun _ x =>
    (Kill.pidWord x.cpu.external p).toNat < pidCounter (traceWith e sig b j))
  · unfold Kill.pidWord
    rw [field_load _ p (off := 692) (by decide)]
    exact entry.history.bound p (.inl live)
  intro _ _ _ _ prev _ step
  rw [(step.otherWords hw diff).2.1]
  exact prev

theorem chosenKernel
    (path : Span e sig (SuccessTameTick w e sig b p c initial) j (traceWith e sig b j) k
      (traceWith e sig b k)) :
    ∀ r, j ≤ r → r < k → (traceWith e sig b r).cpu.CPL = 0 := by
  let s := traceWith e sig b
  refine (path.fold (fun t x => s t = x ∧ ∀ r, j ≤ r → r < t → (s r).cpu.CPL = 0)
    ⟨rfl,fun r lo hi => by omega⟩ ?_).2
  rintro t x y obs ⟨eq,past⟩ edge tick
  subst x
  have dst : s (t+1) = y := (next_trace (b₀ := b) (sig := sig) (k := t) edge).1
  refine ⟨dst,fun r lo hi => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact tick.secure.kernel.priv.1
  · exact past r lo lt

theorem chosenOtherWords (hw : valid w) {u : Fin 16} (ne : u ≠ c)
    (path : Span e sig (SuccessTameTick w e sig b p c initial) j a k d) :
    Kill.stateWord d.cpu.external u = Kill.stateWord a.cpu.external u ∧
    Kill.pidWord d.cpu.external u = Kill.pidWord a.cpu.external u :=
  path.fold (fun _ x => Kill.stateWord x.cpu.external u = Kill.stateWord a.cpu.external u ∧
      Kill.pidWord x.cpu.external u = Kill.pidWord a.cpu.external u) ⟨rfl,rfl⟩
    fun _ _ _ _ prev _ h => ⟨(h.otherWords hw ne).1.trans prev.1,(h.otherWords hw ne).2.1.trans prev.2⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem word_field (x : PlatformState) (u : Fin 16) {off : Nat} (ho : off + 4 ≤ 912) :
    memLoad x.cpu.external (fieldAddr u off) 32 = (field x u off).toBitVec :=
  field_load x u ho

omit [Kernel.Proofs.NetworkConfig] in
theorem familyUsed {x : PlatformState} (fam : Kill.Family x.cpu.external) :
    ∀ u, field x u lm.procStateOff ≠ 0 → pidOf x u < pidCounter x := by
  intro u st
  have used : Kill.stateWord x.cpu.external u ≠ 0 := by
    change memLoad x.cpu.external (fieldAddr u 688) 32 ≠ 0
    rw [word_field x u (off := 688) (by decide)]
    intro z
    exact st (UInt32.toBitVec_inj.mp z)
  have h := (fam u used).2.2
  change (memLoad x.cpu.external (fieldAddr u 692) 32).toNat <
    (memLoad x.cpu.external 0x20d1f4 32).toNat at h
  rw [word_field x u (off := 692) (by decide)] at h
  exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem guardedKernel {k l : Nat}
    (span : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l
      (traceWith e sig b l)) :
    ∀ u, k < u → u < l → (traceWith e sig b u).cpu.CPL = 0 := by
  let s := traceWith e sig b
  refine (span.fold (fun t x => s t = x ∧ ∀ u, k < u → u < t → (s u).cpu.CPL = 0)
    ⟨rfl,fun u lo hi => by omega⟩ ?_).2
  rintro t x y obs ⟨eq,past⟩ edge tick
  subst x
  have dst : s (t+1) = y := (next_trace (b₀ := b) (sig := sig) (k := t) edge).1
  refine ⟨dst,fun u lo hi => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact tick.priv
  · exact past u lo lt

theorem chosenBirth (hw : valid w) (diff : p ≠ c) {f : Nat}
    (entered : Transport.entered pin (traceWith e sig b) f p)
    (nr : regRax (traceWith e sig b f).cpu = 22)
    (cap : field (traceWith e sig b f) p lm.procCanForkOff ≠ 0) (fj : f ≤ j)
    (pre : ∀ u, f < u → u < j → (traceWith e sig b u).cpu.CPL = 0)
    (ppid : field (traceWith e sig b j) p lm.procPidOff = field (traceWith e sig b f) p lm.procPidOff)
    (used : ∀ u, u ≠ c → field (traceWith e sig b j) u lm.procStateOff ≠ 0 →
      pidOf (traceWith e sig b j) u < pidCounter (traceWith e sig b j))
    (path : Span e sig (SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)))
      j (traceWith e sig b j) k (traceWith e sig b k))
    (h : SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    field (traceWith e sig b k) c lm.procStateOff = 0 →
      Transport.live lm (traceWith e sig b (k+1)) c →
      Birth (traceWith e sig b) c j k := by
  intro free now
  let s := traceWith e sig b
  have ker := chosenKernel path
  have here : (s k).cpu.CPL = 0 := h.secure.kernel.priv.1
  have last : (s (k+1)).cpu.CPL = 0 := h.secure.kernel.priv.2
  have jk : j ≤ k := path.fold (fun t _ => j ≤ t) (Nat.le_refl _) fun _ _ _ _ prev _ _ => by omega
  have same (u : Fin 16) (ne : u ≠ c) :
      Kill.stateWord (s (k+1)).cpu.external u = Kill.stateWord (s j).cpu.external u ∧
      Kill.pidWord (s (k+1)).cpu.external u = Kill.pidWord (s j).cpu.external u := by
    have before := chosenOtherWords hw ne path
    have step := h.otherWords hw ne
    exact ⟨step.1.trans before.1,step.2.1.trans before.2⟩
  have stateEq (u : Fin 16) (ne : u ≠ c) :
      field (s (k+1)) u lm.procStateOff = field (s j) u lm.procStateOff :=
    UInt32.toBitVec_inj.mp ((word_field _ u (off := 688) (by decide)).symm.trans
      ((same u ne).1.trans (word_field _ u (off := 688) (by decide))))
  have pidEq (u : Fin 16) (ne : u ≠ c) :
      field (s (k+1)) u lm.procPidOff = field (s j) u lm.procPidOff :=
    UInt32.toBitVec_inj.mp ((word_field _ u (off := 692) (by decide)).symm.trans
      ((same u ne).2.trans (word_field _ u (off := 692) (by decide))))
  have kern : ∀ r, j ≤ r → r ≤ k → (s r).cpu.CPL = 0 := fun r lo hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact here
    · exact ker r lo lt
  refine ⟨fun r lo hi => by rw [kern r (by omega) hi]; decide,?_,⟨p,f,by omega,diff,entered,nr,cap,?_,?_⟩⟩
  · intro u ne live
    have old := used u ne (by rw [← stateEq u ne]; exact live)
    unfold pidOf
    rw [pidEq u ne]
    exact old
  · intro u lo hi
    by_cases early : u < j
    · exact pre u lo early
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact last
    · exact kern u (by omega) (Nat.le_of_lt_succ lt)
  · have published : Kill.stateWord (s (k+1)).cpu.external c ≠ 0 := by
      change memLoad (s (k+1)).cpu.external (fieldAddr c 688) 32 ≠ 0
      rw [word_field _ c (off := 688) (by decide)]
      intro zero
      have z : field (s (k+1)) c lm.procStateOff = 0 := UInt32.toBitVec_inj.mp zero
      exact free_not_live z now
    rcases h.order published with ⟨st,_,_⟩ | ⟨_,_,parent,_⟩
    · have z : Kill.stateWord (s k).cpu.external c = 0 := by
        change memLoad (s k).cpu.external (fieldAddr c 688) 32 = 0
        rw [word_field _ c (off := 688) (by decide)]
        exact congrArg UInt32.toBitVec free
      exact (published (st.trans z)).elim
    · have caller := (same p diff).2
      apply UInt32.toBitVec_inj.mp
      have e1 : (field (s (k+1)) c 696).toBitVec = Kill.parentWord (s (k+1)).cpu.external c :=
        (word_field _ c (off := 696) (by decide)).symm
      have e2 : Kill.pidWord (s j).cpu.external p = (field (s j) p lm.procPidOff).toBitVec :=
        word_field _ p (off := 692) (by decide)
      rw [e1,parent,caller,e2,ppid]

theorem SuccessTameTick.visitUpdate
    (h : SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b) (pn : p ≠ 0) (dz : c ≠ 0) (diff : p ≠ c)
    (run : memLoad (traceWith e sig b j).cpu.external (fieldAddr p 688) 32 = 1)
    (entry : PidRun (traceWith e sig b) j)
    (path : Span e sig (SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)))
      j (traceWith e sig b j) k (traceWith e sig b k)) {f : Nat}
    (entered : Transport.entered pin (traceWith e sig b) f p)
    (nr : regRax (traceWith e sig b f).cpu = 22)
    (cap : field (traceWith e sig b f) p lm.procCanForkOff ≠ 0) (fj : f ≤ j)
    (pre : ∀ u, f < u → u < j → (traceWith e sig b u).cpu.CPL = 0)
    (ppid : field (traceWith e sig b j) p lm.procPidOff = field (traceWith e sig b f) p lm.procPidOff)
    (used : ∀ u, u ≠ c → field (traceWith e sig b j) u lm.procStateOff ≠ 0 →
      pidOf (traceWith e sig b j) u < pidCounter (traceWith e sig b j)) :
    GuardedUpdate VisitInvariant w e sig b k := by
  obtain ⟨runnable,bound⟩ := chosenCaller hb.1 diff run entry path
  have clock := (h.passive hb rfl pn dz).clock
  have next := (h.otherWords hb.1 diff).1.trans runnable
  have prior : ∀ u, u ≠ c → Kill.stateWord (traceWith e sig b k).cpu.external u ≠ 0 →
      (Kill.pidWord (traceWith e sig b k).cpu.external u).toNat < pidCounter (traceWith e sig b j) := by
    intro u ne occ
    obtain ⟨st,num⟩ := chosenOtherWords hb.1 ne path
    have occupied : field (traceWith e sig b j) u lm.procStateOff ≠ 0 := by
      intro zero
      apply occ
      exact st.trans ((word_field _ u (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec zero))
    rw [num]
    change (memLoad (traceWith e sig b j).cpu.external (fieldAddr u 692) 32).toNat < _
    rw [word_field _ u (off := 692) (by decide)]
    exact used u ne occupied
  exact ⟨h.passiveSite hb pn dz,fun cal => cal.frame (Nat.le_succ k) clock,
    h.pid.advance h.roles entry.history (chosenSurvives path)
      (chosenBirth hb.1 diff entered nr cap fj pre ppid used path h)
      (h.occupiedStep hb.1 entry.history path),
    VisitInvariant.afterRoles hb h.secure.kernel.edge h.cpu h.strong.1.2 h.secure.kernel.priv.2
      (h.family hb.1 diff bound prior) (fun parked => (parked p next).elim) clock⟩

theorem chosenServiceParent (hw : valid w) (diff : p ≠ c) (pn : p ≠ 0)
    (run : memLoad a.cpu.external (fieldAddr p 688) 32 = 1) (lo : 4 ≤ initial)
    (path : Span e sig (SuccessTameTick w e sig b p c initial) j a k d)
    (parent : ServiceParent a.cpu.external) : ServiceParent d.cpu.external := by
  refine (path.fold (fun _ x => Kill.stateWord x.cpu.external p = 1 ∧ ServiceParent x.cpu.external)
    ⟨run,parent⟩ ?_).2
  rintro _ _ _ _ ⟨alive,old⟩ _ step
  exact ⟨(step.otherWords hw diff).1.trans alive,
    old.fork step hw diff pn lo (by rw [alive]; decide)⟩

theorem chosenPark (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (pn : p ≠ 0) (dz : c ≠ 0)
    (path : Span e sig (SuccessTameTick w e sig b p c initial) j a k d)
    (live : ForkLive w rs p c (view a) (view d)) : ParkEndpoint a d ∧ ParkSlot 0 a d := by
  have cpu := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ tick => tick.cpu
  refine ⟨ParkEndpoint.guarded cpu dma (chosenFilter live) ?_,
    chosenOtherState hw dz.symm path,?_⟩
  · intro before i dead f
    obtain ⟨state,entries⟩ := chosenDormant hw path live dead
    rw [← Direct.FsRecovery.entry_number,entries f,Direct.FsRecovery.entry_number]
    exact before i (by rw [← state]; exact dead) f
  · apply (chosenRecord live pn.symm dz.symm).mono
    intro q hit
    unfold SysTransition.SavedFrame Window at hit
    rw [Direct.Schedule.procTF_nat] at hit
    unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
