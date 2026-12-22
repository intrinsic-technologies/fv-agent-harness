import Kernel.Proofs.FamilyVectorIOWriteStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View} {a b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem invalidK (h : Caller t ret x) (lo : 0x1220000 ≤ t.toNat) (hi : t.toNat + 384 ≤ 0x1240000)
    (bad : 17 ≤ x.regs[1].toNat) :
    SCert (10+(1+(1+9))) x (Exited t ret x einval
      (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6])) := by
  refine StackCopy.SCert.bind (enterK h lo hi) fun y e => ?_
  apply StackCopy.SCert.atPc e.pc
  refine StackCopy.SCert.issue VectorIO.ip2029df rfl trivial (fun _ => StackCopy.InStack.nil)
    (StackCopy.tame_auto VectorIO.ip2029df StackCopy.bool_true_rfl StackCopy.mxField_rfl) fun _ => ?_
  change SCert (1+9) ⟨0x2029e3,y.regs,(cmpSpec y.regs[1] 16).store y.flags,y.ram⟩ _
  refine StackCopy.Rules.jcc32 VectorIO.ip2029e3 0x202a9f 0x2029e9 (by decide +kernel) rfl
    (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,e.cnt,above16 _ bad,ite_true]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finish h rfl e.sp ?_) ?_
  · simpa [e.mem] using h.words
  intro z out
  rw [e.r12,e.mem] at out
  exact out

omit [Kernel.Proofs.NetworkConfig] in
theorem prologueFrame (h : Caller t ret x) (hi : t.toNat + 384 ≤ 0x1240000) :
    Frame (fun p => p.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ p.toNat) x.ram
      (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6]) := by
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have b328 : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  refine Frame.afterWrite _ _ _ ((UserCopy.saved_frame h.upper x).mono fun p hp win => ?_) ?_ ?_
  · unfold Window at win
    rw [b328] at win
    omega
  · omega
  · intro p hp l u
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem faultK {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] ≠ 0) :
    SCert 3 v (fun z => z.pc = 0x202a9f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) :=
  StackCopy.SCert.weaken (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyCheck pc)
    fun z h => ⟨by rw [h.1,ite_eq_right r],h.2.2.1 4 (by decide) (by decide),h.2.2.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem emptyK {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] = 0) (n : v.regs[3] = 0) :
    SCert (3+(2+1)) v (fun z => z.pc = 0x202a9f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyCheck pc)
    fun y1 h1 => ?_
  have p1 : y1.pc = 0x202a0f := by rw [h1.1,ite_eq_left r]
  have b3 : y1.regs[3] = 0 := by rw [h1.2.2.1 3 (by decide) (by decide),n]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.countCheck p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a9c := by rw [h2.1,ite_eq_left b3]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.noVectors p2) fun z h3 => ⟨h3.1,?_,?_⟩
  · rw [h3.2.2.1 4 (by decide) (by decide),h2.2.1,h1.2.2.1 4 (by decide) (by decide)]
  · rw [h3.2.2.2,h2.2.2,h1.2.2.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem loopK {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] = 0) (n : v.regs[3] ≠ 0)
    (bp : v.regs[5] = t+368) :
    SCert (3+(2+3)) v (fun z => z.pc = 0x202a30 ∧ z.regs[14] = t+72 ∧ z.regs[13] = 0 ∧
      z.regs[12] = efault ∧ KeepsRegs [12,13,14] v.regs z.regs ∧ z.ram = v.ram) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyCheck pc)
    fun y1 h1 => ?_
  have p1 : y1.pc = 0x202a0f := by rw [h1.1,ite_eq_left r]
  have b3 : ¬ y1.regs[3] = 0 := by rw [h1.2.2.1 3 (by decide) (by decide)]; exact n
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.countCheck p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a18 := by rw [h2.1,ite_eq_right b3]
  have b5 : y2.regs[5] = t+368 := by rw [h2.2.1,h1.2.2.1 5 (by decide) (by decide),bp]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.loopStart p2 b5)
    fun z h3 => ⟨h3.1,h3.2.1,h3.2.2.1,?_,?_,?_⟩
  · rw [h3.2.2.2.1 12 (by decide) (by decide),h2.2.1]
    exact h1.2.1
  · intro k hk nk
    simp at nk
    rw [h3.2.2.2.1 k hk (by simp; omega),h2.2.1,h1.2.2.1 k hk (by simp; omega)]
  · rw [h3.2.2.2.2,h2.2.2,h1.2.2.2]

structure WritevDone (w : InitialWorld) (t ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = t+384
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  kept : Frame SysTransition.WriteInputs x.ram y.ram
  drv : Frame DwordCompare.Write.DriverWindow x.ram y.ram
  high : Frame (HighStack t) x.ram y.ram
  tables : Direct.FsRun.RuntimeTables w y.ram
  chan : Direct.FsRun.SameChannels x.ram y.ram

theorem exitPlanW (he : EnvValid c6iMetalLayout e) (env : Env i t (view a))
    (trail : Trail w e a b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (h : Caller t ret (view a)) (ex : WAtExit w t ret (view a) (view b)) :
    Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j b) 9 j b
      (fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have cert := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finish h ex.pc ex.sp ex.words
  refine (stackPlanK (C := C) (j := j) he trail.1 trail.2.1 (HighCopy.PoolLog.protects trail.1.world) kc
    cert).weaken ?_
  intro _ c ⟨r,code⟩
  obtain ⟨tc,y,out,pcy,regs,mem⟩ := TrapResult.split r
  refine ⟨TrapResult.then trail (Trail.close tc ?_),code⟩
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = y.regs[k] := by rw [regs]
  rw [out.mem] at mem
  exact ⟨pcy.trans out.pc,(rg 4 (by decide)).trans out.sp,(rg 3 (by decide)).trans out.bx,
    (rg 5 (by decide)).trans out.bp,(rg 12 (by decide)).trans out.r12,
    (rg 13 (by decide)).trans out.r13,(rg 14 (by decide)).trans out.r14,
    (rg 15 (by decide)).trans out.r15,ex.kept.trans (mem.mono fun _ hp => hp.1),
    ex.drv.trans (mem.mono fun _ hp => driverIn hp),
    ex.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
    ex.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
    ex.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩

theorem exitFromW (env : Env i t x) {Q : View → Prop} {c g : PlatformState}
    (cp : WCopied w i t ret x (view c))
    (sub : ∀ z, Q z → z.pc = 0x202a9f ∧ z.regs[4] = (view c).regs[4] ∧ z.ram = (view c).ram)
    (res : HighCert.TrapResult NoDev w e c Q g) : Trail w e c g ∧ WAtExit w t ret x (view g) := by
  have lo := env.lo
  have hi := env.hi
  obtain ⟨tr,z,q,pcz,regs,mem⟩ := TrapResult.split res
  obtain ⟨zpc,zsp,zram⟩ := sub z q
  rw [zram] at mem
  refine ⟨tr,pcz.trans zpc,by rw [regs,zsp]; exact cp.sp,
    env.savesIn (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2) cp.words,
    cp.kept.trans (mem.mono fun _ hp => hp.1),cp.drv.trans (mem.mono fun _ hp => driverIn hp),
    cp.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
    cp.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
    cp.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩

theorem afterCopyW (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0) (calls : SysTransition.WriteFileCalls)
    {c : PlatformState} (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : WCopied w i t ret x (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j c) n j c
      (fun _ g => (Trail w e c g ∧ WAtExit w t ret x (view g)) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have safe := HighCopy.PoolLog.protects ready.world
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc (faultK cp.pc r)).weaken
      fun hh => ⟨exitFromW env cp (fun _ q => q) hh.1,hh.2⟩⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc (emptyK cp.pc r n)).weaken
      fun hh => ⟨exitFromW env cp (fun _ q => q) hh.1,hh.2⟩⟩
  obtain ⟨m,plan⟩ := bindSegments
    (S := fun _ g => (Trail w e c g ∧ WAtExit w t ret x (view g)) ∧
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
      have r0 : WRound w i t ret x 0 0 (view d) := by
        refine ⟨⟨pcz.trans zpc,?_,?_,?_⟩,?_,(rg 12 (by decide)).trans z12,
          (rg 13 (by decide)).trans z13,?_,pos,env.savesIn fr cp.words,
          by rw [fr.load fdin]; exact cp.fd,cp.kept.trans (mem.mono fun _ hp => hp.1),
          cp.drv.trans (mem.mono fun _ hp => driverIn hp),
          cp.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
          cp.io.keep (mem.mono fun q hq => by
            rcases hq with hq | hq
            · unfold Window at hq; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
            · exact layoutIn hq) fun q _ hq => keep q hq,
          cp.tree.frame (mem.mono fun _ => pagesIn),fun p hp => keep p (cp.present p hp),
          cp.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
          cp.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
            Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩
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
      obtain ⟨n',_,p'⟩ := loopPlanW (C := C) (sig := sig) he env small deep Ci calls _ 0 0 d j' rfl
        tr.1 tr.2.1 r0 code
      refine ⟨n',p'.weaken fun h' => ?_⟩
      exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
  exact ⟨_+m,by omega,plan⟩

theorem invalidPlanW (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg
    (HighCopy.PoolLog.protects ready.world) kc
    (invalidK h (by omega) (by omega) bad)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,ex,pcz,regs,mem⟩ := TrapResult.split res
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
  rw [ex.mem] at mem
  have fr : Frame (fun q => Inputs q ∧ (q.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ q.toNat))
      (view a).ram (view c).ram :=
    ((prologueFrame h (by omega)).mono fun _ hq => hq.2).trans (mem.mono fun _ hp => hp.1)
  refine ⟨Trail.close tr ⟨pcz.trans ex.pc,(rg 4 (by decide)).trans ex.sp,
    (rg 3 (by decide)).trans ex.bx,(rg 5 (by decide)).trans ex.bp,(rg 12 (by decide)).trans ex.r12,
    (rg 13 (by decide)).trans ex.r13,(rg 14 (by decide)).trans ex.r14,(rg 15 (by decide)).trans ex.r15,
    fr.mono fun q hq => ⟨hq.1,by
      rcases hq.2 with h | h
      · exact .inl (by omega)
      · unfold BootPT.area at h; exact .inr (by omega)⟩,
    fr.mono fun q hq => ⟨driverIn hq,.inl (by unfold DwordCompare.Write.DriverWindow at hq; omega)⟩,
    fr.mono fun q hq => ⟨stackInput (by have := hq.1; omega) hq.2,.inr (by have := hq.1; omega)⟩,
    fs.frame (fr.mono fun q hq => ⟨Direct.FsRun.Records.input hq,.inl (by
      have := recordsLow hq; omega)⟩),
    Direct.FsRun.TableBytes.channels (fr.mono fun q hq =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),.inl (by
        have := recordsLow (Direct.FsRun.TableBytes.records hq); omega)⟩)⟩,code⟩

theorem writevTrapPlanW (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0)
    (calls : SysTransition.WriteFileCalls) (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  by_cases small : (view a).regs[1].toNat ≤ 16
  rotate_left
  · exact invalidPlanW he h env (by omega) ready seg fs kc
  obtain ⟨n,pos,p⟩ := startPlanW (C := C) (sig := sig) (j := j) he h env small Ci ready seg fs io kc
  obtain ⟨m,plan⟩ := bindSegments
    (S := fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS) p
    fun {j' c} hc => by
      obtain ⟨⟨tr,cp⟩,kc'⟩ := hc
      obtain ⟨n1,_,p1⟩ := afterCopyW (C := C) (sig := sig) (j := j') he env small deep Ci calls
        tr.1 tr.2.1 cp kc'
      obtain ⟨m1,p2⟩ := bindSegments
        (S := fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) p1
        fun {j'' g} hg => by
          obtain ⟨⟨tr2,ex⟩,kg⟩ := hg
          exact ⟨9,exitPlanW (C := C) (sig := sig) (j := j'') he env (TrapResult.then tr tr2) kg h ex⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨n+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
