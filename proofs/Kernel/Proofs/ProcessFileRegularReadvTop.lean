import Kernel.Proofs.ProcessFileRegularReadvLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.RegularRead
open Direct.ProcessFiles.Regular (ReadMotion readMotion)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View} {a b : PlatformState} {J : Addr → UInt8 → Prop}

theorem startPlanMotion (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16) (Ci : C → i ≠ 0)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (pool : Direct.HighCopy.PoolBacked a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => (Trail w e a c ∧ Copied w i t ret (view a) (view c) ∧
        Progress (view a).ram (view c).ram) ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,track⟩ := startTrack ready.world h env small
  have lo := env.lo
  have hi := env.hi
  have len := shiftLen small
  refine ⟨n,pos,(trackPlanK (j := j) he ready seg (UserCopy.Bulk.slotStores.protects ready.world true i)
    kc (track (C := C) Ci)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,⟨y,at₀,r⟩,pcz,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view a).ram (view c).ram := tr.2.2.2.2.2.1
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
  have b16 : (t-16 : Addr).toNat = t.toNat - 16 := env.below16
  have bs : (t-16 : Addr) - 16 = t - 32 := by bv_omega
  have b32 : (t-32 : Addr).toNat = t.toNat - 32 := by
    rw [← bs]
    exact env.below32
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have far : Frame (fun p => p.toNat < t.toNat - 32 ∨ t.toNat + 376 ≤ p.toNat) (view a).ram z.ram := by
    refine (copyFrame h env at₀).mono (fun p hp win => ?_) |>.trans
      (r.frame.mono fun p hp => ⟨fun s => ?_,fun d => ?_⟩)
    · unfold Window at win
      omega
    · unfold Direct.UserCopy.Bulk.scratch Window at s
      rw [bs,b32] at s
      omega
    · unfold Direct.UserCopy.Bulk.dest Window at d
      simp only [Bool.false_eq_true,ite_false] at d
      rw [b64,len] at d
      omega
  have fa : Frame (fun p => Inputs p ∧ (p.toNat < t.toNat - 32 ∨ t.toNat + 376 ≤ p.toNat))
      (view a).ram (view c).ram :=
    (far.mono fun _ hp => hp.2).trans (mem.mono fun _ hp => hp.1)
  have outStack (q : Addr) (hq : q.toNat < 0x1220000 ∨ 0x1240000 ≤ q.toNat) :
      q.toNat < t.toNat - 32 ∨ t.toNat + 376 ≤ q.toNat := by omega
  have hy := at₀.mem
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  have win56 : Frame (fun p => ¬ Window (t.toNat+56) 8 p)
      (memStore (UserCopy.saved (t+328) (view a)) (t+320) (view a).regs[6]) y.ram := by
    rw [hy]
    have := storeFrame (memStore (UserCopy.saved (t+328) (view a)) (t+320) (view a).regs[6]) (t+56)
      (0x2028ff : Addr) (by omega)
    rw [b56] at this
    exact this
  have copied : Frame (fun p => ¬ Window (t.toNat+56) 8 p ∧ t.toNat + 320 ≤ p.toNat ∧
      p.toNat < t.toNat + 384) (memStore (UserCopy.saved (t+328) (view a)) (t+320) (view a).regs[6])
      (view c).ram :=
    (win56.mono fun _ hp => hp.1).trans ((r.frame.mono fun p hp => ⟨fun s => by
        unfold Direct.UserCopy.Bulk.scratch Window at s
        rw [bs,b32] at s
        have := hp.2.1
        omega,fun d => by
        unfold Direct.UserCopy.Bulk.dest Window at d
        simp only [Bool.false_eq_true,ite_false] at d
        rw [b64,len] at d
        have := hp.2.1
        omega⟩).trans
      (mem.mono fun p hp => stackInput (by have := hp.2.1; omega) (by have := hp.2.2; omega)))
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have b328 : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  have chanC : Progress (view a).ram (view c).ram :=
    Progress.records (fa.mono fun q hq =>
      ⟨Direct.FsRun.Records.input hq,outStack q (.inl (by
        have := recordsLow hq; omega))⟩)
  refine ⟨⟨tr,⟨(pcz.trans r.pc),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,chanC⟩,code⟩
  · rw [rg 4 (by decide),r.sp]
    bv_omega
  · rw [rg 3 (by decide),r.bx]
    exact at₀.cnt
  · rw [rg 5 (by decide),r.bp]
    exact at₀.bp
  · rw [rg 15 (by decide),r.r15]
    exact at₀.proc
  · refine (h.words).frame ⟨by omega,by omega,fun p l u => by unfold Direct.Workspace; omega⟩
      (copied.mono fun q hq => ?_)
    unfold Window at hq
    rw [b328] at hq
    exact ⟨fun win => by unfold Window at win; omega,by omega,by omega⟩
  · have g : Inside (fun p => ¬ Window (t.toNat+56) 8 p ∧ t.toNat + 320 ≤ p.toNat ∧
        p.toNat < t.toNat + 384) (t+320) (64/8) :=
      ⟨by omega,by omega,fun p l u => ⟨fun win => by unfold Window at win; omega,by omega,by omega⟩⟩
    rw [copied.load g,read_back _ _ _ (by decide) (by decide)]
  · exact fa.mono fun q hq => ⟨hq.1,by have := hq.2.1; omega⟩
  · exact residentMove env.ctx fa (fun q hq => ⟨layoutIn hq,outStack q (.inl (by
      have := layoutLow hq; omega))⟩)
      (fun q hq => ⟨pagesIn hq,outStack q (.inr (by have := pagesHigh hq; omega))⟩) keep
  · exact fs.frame (fa.mono fun q hq => ⟨Direct.FsRun.Records.input hq,outStack q (.inl (by
      have := recordsLow hq; omega))⟩)
  · exact pool.keep keep

theorem exitPlanMotion (he : EnvValid c6iMetalLayout e) (safe : Direct.HighCert.Protects w J)
    (trail : Trail w e a b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (h : Caller t ret (view a)) (ex : AtExitMotion w t ret (view a) (view b)) :
    Resume.PlanCost e sig (SegCheck w e sig C J j b) 9 j b
      (fun _ c => HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ ReadMotion a.cpu.external c.cpu.external) := by
  have cert := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.finish h ex.exit.pc ex.exit.sp
    ex.exit.words
  refine (stackPlanK (C := C) (j := j) he trail.1 trail.2.1 safe kc cert).weaken ?_
  intro _ c ⟨r,code⟩
  obtain ⟨tc,y,out,pcy,regs,mem⟩ := TrapResult.split r
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = y.regs[k] := by rw [regs]
  rw [out.mem] at mem
  have last := ex.chan.trans (Progress.records (mem.mono fun _ hp => Direct.FsRun.Records.input hp))
  refine ⟨TrapResult.then trail (Trail.close tc ?_),code,last.motion⟩
  exact ⟨⟨pcy.trans out.pc,(rg 4 (by decide)).trans out.sp,(rg 3 (by decide)).trans out.bx,
    (rg 5 (by decide)).trans out.bp,(rg 12 (by decide)).trans out.r12,
    (rg 13 (by decide)).trans out.r13,(rg 14 (by decide)).trans out.r14,
    (rg 15 (by decide)).trans out.r15,ex.exit.unt.trans (mem.mono fun _ hp => hp.1)⟩,
    ex.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
    last.channels⟩

theorem exitFromMotion (env : Env i t x) {Q : View → Prop} {c g : PlatformState}
    (cp : Copied w i t ret x (view c)) (chan : Progress x.ram (view c).ram)
    (sub : ∀ z, Q z → z.pc = 0x20299f ∧ z.regs[4] = (view c).regs[4] ∧ z.ram = (view c).ram)
    (res : HighCert.TrapResult NoDev w e c Q g) : Trail w e c g ∧ AtExitMotion w t ret x (view g) := by
  have ex := exitFrom env cp sub res
  obtain ⟨tr,z,q,_,_,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view c).ram (view g).ram := tr.2.2.2.2.2.1
  rw [(sub z q).2.2] at mem
  exact ⟨ex.1,ex.2,cp.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
    cp.pool.keep keep,chan.trans (Progress.records (mem.mono fun _ hp =>
      Direct.FsRun.Records.input hp))⟩

theorem afterCopyMotion (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (Ci : C → i ≠ 0) {c : PlatformState} (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : Copied w i t ret x (view c)) (chan : Progress x.ram (view c).ram)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j c) n j c
      (fun _ g => (Trail w e c g ∧ AtExitMotion w t ret x (view g)) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have safe := UserCopy.Bulk.slotStores.protects ready.world true i
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc (faultK cp.pc r)).weaken
      fun hh => ⟨exitFromMotion env cp chan (fun _ q => q) hh.1,hh.2⟩⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc (emptyK cp.pc r n)).weaken
      fun hh => ⟨exitFromMotion env cp chan (fun _ q => q) hh.1,hh.2⟩⟩
  obtain ⟨m,plan⟩ := bindSegments
    (S := fun _ g => (Trail w e c g ∧ AtExitMotion w t ret x (view g)) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    (stackPlanK (C := C) (sig := sig) (j := j) he ready seg safe kc (loopK cp.pc r n cp.bp))
    fun {j' d} hh => by
      obtain ⟨res,code⟩ := hh
      obtain ⟨tr,z,⟨zpc,z14,z13,z12,zkeep,zram⟩,pcz,regs,mem⟩ := TrapResult.split res
      rw [zram] at mem
      have keep : Direct.HighCert.Backing (view c).ram (view d).ram := tr.2.2.2.2.2.1
      have rg (k : Nat) (hk : k < 32) : (view d).regs[k] = z.regs[k] := by rw [regs]
      have fr : Frame (Kept56 t) (view c).ram (view d).ram :=
        mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2
      have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
      have fdin : Inside (Kept56 t) (t+320) (64/8) :=
        ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
      have pos : 0 < x.regs[1].toNat := by
        rw [← cp.bx] at small ⊢
        rcases Nat.eq_zero_or_pos (view c).regs[3].toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) n
        · exact h0
      have r0 : Round w i t ret x 0 0 (view d) := by
        refine ⟨⟨pcz.trans zpc,?_,?_,?_⟩,?_,(rg 12 (by decide)).trans z12,
          (rg 13 (by decide)).trans z13,?_,pos,env.savesIn fr cp.words,
          cp.unt.trans (mem.mono fun _ hp => hp.1),by rw [fr.load fdin]; exact cp.fd,
          residentMove cp.ctx mem (fun _ => layoutIn) (fun _ => pagesIn) keep,
          cp.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),cp.pool.keep keep⟩
        · rw [rg 4 (by decide),zkeep 4 (by decide) (by decide)]
          exact cp.sp
        · rw [rg 5 (by decide),zkeep 5 (by decide) (by decide)]
          exact cp.bp
        · rw [rg 14 (by decide),z14,show bump (16*0) = 0 from rfl]
          bv_omega
        · rw [rg 3 (by decide),zkeep 3 (by decide) (by decide),cp.bx,show bump 0 = 0 from rfl]
          simp
        · rw [rg 15 (by decide),zkeep 15 (by decide) (by decide)]
          exact cp.r15
      have chD : Progress x.ram (view d).ram :=
        chan.trans (Progress.records (mem.mono fun _ hp =>
          Direct.FsRun.Records.input hp))
      obtain ⟨n',_,p'⟩ := loopPlanMotion (C := C) (sig := sig) he env small Ci _ 0 0 d j' rfl tr.1 tr.2.1 r0
        code chD
      refine ⟨n',p'.weaken fun h' => ?_⟩
      exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
  exact ⟨_+m,by omega,plan⟩

theorem invalidPlanMotion (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ ReadMotion a.cpu.external c.cpu.external) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg
    (UserCopy.Bulk.slotStores.protects ready.world true i) kc
    (invalidK h (by omega) (by omega) bad)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,ex,pcz,regs,mem⟩ := TrapResult.split res
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
  rw [ex.mem] at mem
  have fr : Frame (fun q => Inputs q ∧ (q.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ q.toNat))
      (view a).ram (view c).ram :=
    ((prologueFrame h (by omega)).mono fun _ hq => hq.2).trans (mem.mono fun _ hp => hp.1)
  have unchanged := Progress.records (fr.mono fun q hq =>
    ⟨Direct.FsRun.Records.input hq,.inl (by have := recordsLow hq; omega)⟩)
  refine ⟨Trail.close tr ⟨⟨pcz.trans ex.pc,(rg 4 (by decide)).trans ex.sp,
    (rg 3 (by decide)).trans ex.bx,(rg 5 (by decide)).trans ex.bp,(rg 12 (by decide)).trans ex.r12,
    (rg 13 (by decide)).trans ex.r13,(rg 14 (by decide)).trans ex.r14,(rg 15 (by decide)).trans ex.r15,
    fr.mono fun q hq => ⟨hq.1,by have := hq.2.1; omega⟩⟩,
    fs.frame (fr.mono fun q hq => ⟨Direct.FsRun.Records.input hq,.inl (by
      have := recordsLow hq; omega)⟩),
    unchanged.channels⟩,code,unchanged.motion⟩

theorem readvTrapPlanMotion (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (Ci : C → i ≠ 0) (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (pool : Direct.HighCopy.PoolBacked a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ ReadMotion a.cpu.external c.cpu.external) := by
  by_cases small : (view a).regs[1].toNat ≤ 16
  rotate_left
  · exact invalidPlanMotion he h env (by omega) ready seg fs kc
  have safe := UserCopy.Bulk.slotStores.protects ready.world true i
  obtain ⟨n,pos,p⟩ := startPlanMotion (C := C) (sig := sig) (j := j) he h env small Ci ready seg fs pool kc
  obtain ⟨m,plan⟩ := bindSegments
    (S := fun _ c => HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS ∧ ReadMotion a.cpu.external c.cpu.external) p
    fun {j' c} hc => by
      obtain ⟨⟨tr,cp,chan⟩,kc'⟩ := hc
      obtain ⟨n1,_,p1⟩ := afterCopyMotion (C := C) (sig := sig) (j := j') he env small Ci tr.1 tr.2.1 cp chan kc'
      obtain ⟨m1,p2⟩ := bindSegments
        (S := fun _ c => HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS ∧ ReadMotion a.cpu.external c.cpu.external) p1
        fun {j'' g} hg => by
          obtain ⟨⟨tr2,ex⟩,kg⟩ := hg
          exact ⟨9,exitPlanMotion (C := C) (sig := sig) (j := j'') he safe (TrapResult.then tr tr2) kg h ex⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨n+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.RegularRead

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
set_option autoImplicit false

theorem readvMotion : ReadvMotion := by
  intro w e sig C i t ret j a he h env ci ready seg fs pool kc
  exact SlotModel.VectorIO.RegularRead.readvTrapPlanMotion
    (sig := sig) (j := j) he h env ci ready seg fs pool kc

end Kernel.Proofs.Direct.ProcessFiles.Regular
