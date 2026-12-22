import Kernel.Proofs.NicAdminChdirFilter
import Kernel.Proofs.PrepMapSeekEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt EndAtCwd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds inoId inoRefs inoNlink)
open Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod (RowStep followLeafV)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

open SlotModel.ProcessRun (chdirClearRam)
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
variable {P : Ram → Prop}
  (read : ∀ {r t}, Frame Direct.FsRun.Records r t → P r → P t)
  (swap : ∀ {m} (slot : Fin 16) {n o}, n < 256 → o < 256 →
    memLoad m (fieldAddr slot 688) 32 = 1 →
    memLoad m (fieldAddr slot 724) 32 = BitVec.ofNat 32 o →
    (0xf000 : BitVec 32) &&& memLoad m (inodeAddr n + 16) 32 = 0x4000 →
    P m → P (chdirStoreRam m slot n o))
  (drop : ∀ {m o}, 4 ≤ o → o < 256 → RamfsInv Direct.FsRun.poolWords m →
    inoId m o ≠ 0 → inoRefs m o ||| inoNlink m o = 0 → P m →
    P (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o))

include read in
private theorem chdirFailIndex (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c)) (kept : P yP.ram)
    (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) (view h).ram yP.ram)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : SysTransition.Driver.Framed.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] ≠ 0x4000000000000000 ∧
      u.ram = yP.ram ∧ u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ P c.cpu.external) := by
  refine ⟨n,((followLeafM (k := l2) b (kernelHandler he) seg.ready seg.kernel mtP cert).map
    (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨seg.ready.world,.inl hit⟩).weaken ?_⟩
  rintro l3 d ⟨_,seg3,z,⟨u,ret,nb,uram,u15⟩,mtz⟩
  have res : PathResult (view h).regs (view h).ram z :=
    ⟨ret.pc,ret.sp,ret.bx,(ret.keep 15 (by decide) (by decide)).trans (u15.trans r15),
      by rw [ret.keep 0 (by decide) (by decide)]; exact nb,
      by rw [ret.ram,uram]; exact PathEffect.scratch fr⟩
  have out := res.actual mtz
  have same : Frame Direct.FsRun.Records yP.ram d.cpu.external := by
    rw [← uram,← ret.ram]
    exact mtz.mem.mono fun _ hp => hp.input
  exact ⟨.inl (out.endAt (seg.trans seg3)),out.value,read same kept⟩

include read in
private theorem chdirSucceedIndex (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c)) {R : Ram} (eff : ChdirEffect i (view h).ram R)
    (kept : P R)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : SysTransition.Driver.Framed.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] = 0 ∧ u.ram = R ∧
      u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ P c.cpu.external) := by
  refine ⟨n,((followLeafM (k := l2) b (kernelHandler he) seg.ready seg.kernel mtP cert).map
    (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨seg.ready.world,.inl hit⟩).weaken ?_⟩
  rintro l3 d ⟨_,seg3,z,⟨u,ret,u0,uram,u15⟩,mtz⟩
  have s := seg.trans seg3
  have zram : z.ram = R := ret.ram.trans uram
  have mz : Frame Inputs R (view d).ram := by
    rw [← zram]
    exact mtz.mem
  have cr (t : Nat) (ht : t < 32) : (view d).regs[t] = z.regs[t] := by rw [mtz.regs]
  have rd724 := Kernel.Proofs.Direct.ProcessRun.field_workspace i (off := 724) (n := 4) (by decide)
  have g : Inside Inputs (fieldAddr i 724) 4 :=
    ⟨rd724.1,rd724.2.1,fun q lo hi => (Or.inl (rd724.2.2 q lo hi) : Inputs q)⟩
  have cwdEq : memLoad d.cpu.external (fieldAddr i 724) 32 = memLoad R (fieldAddr i 724) 32 :=
    mz.load (n := 32) g
  refine ⟨.inr ⟨s.body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx,
    mtz.pc.trans ret.pc,(cr 4 (by decide)).trans ret.sp,(cr 3 (by decide)).trans ret.bx,
    (cr 15 (by decide)).trans ((ret.keep 15 (by decide) (by decide)).trans (u15.trans r15)),
    eff.keep.trans (mz.mono fun _ hq => hq.1),
    fun rt => (eff.tables rt).frame (mz.mono fun _ hp => FsRun.Records.input hp),
    FsRun.SameChannels.of_files (eff.files.trans
      (mz.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp))),
    by rw [cwdEq]; exact eff.cwd⟩,?_,read (mz.mono fun _ hp => hp.input) kept⟩
  rw [cr 0 (by decide),ret.keep 0 (by decide) (by decide),u0]
  decide

include read swap drop in
private theorem chdirAfterIndex (prior : P h.cpu.external)
    (active : memLoad h.cpu.external (fieldAddr i 688) 32 = 1) (he : EnvValid c6iMetalLayout e) (rth : FsRun.RuntimeTables w h.cpu.external)
    (entry : FamilyFiles.AllowedEntry i (view h)) (seg : SegEnd w e sig b l h l2 c)
    {y1 x1 yP : View} (call1 : ChdirCall (view h).regs (view h).ram y1)
    (mt1 : Matches y1 x1) (post : Resolve.Post x1 0x123fe40 0x204d4a yP)
    (mtP : Matches yP (view c)) (pr : Kernel.Proofs.Direct.Present yP.ram) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ P c.cpu.external) := by
  have back : ChdirBack (view h).regs yP := chdirBackOf call1 mt1 entry.ret post
  have fr := chdirFrameHY call1 mt1 post
  have kept : P yP.ram := by
    refine read (fr.mono ?_) prior
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold pathScratch Window
    unfold Direct.FsRun.Records at hp
    omega
  have r15 : yP.regs[15] = (view h).regs[15] :=
    post.r15.trans (by rw [mt1.regs]; exact call1.keep 15 (by decide) (by decide))
  have bxr : yP.regs[3] = entryAddr i :=
    post.bx.trans (by rw [mt1.regs]; exact call1.bx.trans entry.proc)
  have r8 : x1.regs[8] = 0x123ff04 := by rw [mt1.regs]; exact call1.ino
  have rtY : FsRun.RuntimeTables w yP.ram := (PathEffect.scratch fr).tables rth
  have oldY : (memLoad yP.ram (fieldAddr i 724) 32).toNat < 256 := by
    rw [fr.load (n := 32) (chdirCwdInside i)]
    exact entry.cwd
  by_cases ok : yP.regs[0] = 0
  case neg =>
    exact chdirFailIndex read he seg mtP kept fr r15 ((ChdirReplay.Framed.chdirErr back ok).weaken
      fun z ⟨u,hu,ur,um⟩ => ⟨u,hu,by rw [ur]; exact post.nonblocking,um,by rw [ur]⟩)
  have ino := (post.success ok).ino
  rw [r8] at ino
  rcases ino.symm with absent | small
  · exact chdirFailIndex read he seg mtP kept fr r15 ((ChdirReplay.Framed.chdirNoEntS back ok absent).weaken
      fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  obtain ⟨nn,hino,hn⟩ : ∃ nn, memLoad yP.ram (0x123ff04#64) 32 = BitVec.ofNat 32 nn ∧
      nn < 256 :=
    ⟨_,ofNat_toNat32 _,small⟩
  by_cases dir : ((0xf000 : BitVec 32) &&& memLoad yP.ram (inodeAddr nn + 16#64) 32) = 0x4000
  case neg =>
    exact chdirFailIndex read he seg mtP kept fr r15
      ((ChdirReplay.Framed.chdirNotDirS back ok hn hino dir).weaken
        fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  have perm := ChdirReplay.Framed.chdirToPermS back bxr ok hn hino dir
  by_cases yes : FsRun.Resolve.curSearch yP.ram nn (memLoad yP.ram (entryAddr i + 0x2bc) 32)
  case neg =>
    exact chdirFailIndex read he seg mtP kept fr r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.chdirNoSearchS back hz.1 yes).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,by rw [v0]; decide,vm,v15.trans hz.2⟩)
  obtain ⟨o,ho,hoo⟩ : ∃ o, memLoad yP.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o ∧ o < 256 :=
    ⟨_,ofNat_toNat32 _,oldY⟩
  have effS : ChdirEffect i (view h).ram (chdirStoreRam yP.ram i nn o) :=
    ChdirEffect.store fr pr hn hoo
  have running : memLoad yP.ram (fieldAddr i 688) 32 = 1 := by
    refine (fr.load (n := 32) ?_).trans active
    have rd := Direct.ProcessRun.field_workspace i (off := 688) (n := 4) (by decide)
    have addr := Direct.ProcessRun.field_nat i (off := 688) (by decide)
    have := i.isLt
    refine ⟨rd.1,rd.2.1,fun q lo hi => ⟨.inl (rd.2.2 q lo hi),?_⟩⟩
    unfold pathScratch Window
    omega
  have stored := swap i hn hoo running ho dir kept
  by_cases zero : o = 0
  · exact chdirSucceedIndex read he seg mtP effS stored r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepZeroL back hz.1 yes hn ho hoo zero).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases used : inoId (chdirStoreRam yP.ram i nn o) o = 0
  · exact chdirSucceedIndex read he seg mtP effS stored r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepUnusedL back hz.1 yes hn ho hoo zero used).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases held : inoRefs (chdirStoreRam yP.ram i nn o) o |||
      inoNlink (chdirStoreRam yP.ram i nn o) o = 0
  case neg =>
    exact chdirSucceedIndex read he seg mtP effS stored r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepHeldL back hz.1 yes hn ho hoo zero used held).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  have rtS : FsRun.RuntimeTables w (chdirStoreRam yP.ram i nn o) := chdirStoreTables rtY pr hn hoo
  have lo := chdirFreeIndex rtS zero held
  have ch := chdirFreeChange lo hoo rtS.boot.fs
  have eff := effS.release ch hoo
  have cleared := drop lo hoo rtS.boot.fs used held stored
  exact chdirSucceedIndex read he seg mtP eff cleared r15 (perm.bind fun z hz =>
    (ChdirReplay.Framed.ChdirLow.freeOldL back hz.1 yes hn ho hoo zero used held rtS.boot.fs
      (by decide)).weaken
      fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)

include read swap drop in
private theorem chdirFromCallIndex (prior : P h.cpu.external)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 16 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rth : FsRun.RuntimeTables w h.cpu.external) (hm : restricted w h.cpu.external)
    {c1 : PlatformState} (steps1 : Span e sig (SlotModel.KernelChecked w e sig) l h l1 c1)
    (seg1 : SegEnd w e sig b l h l1 c1) {y1 : View}
    (call1 : ChdirCall (view h).regs (view h).ram y1) (mt1 : Matches y1 (view c1)) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l1 c1 (fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ P c.cpu.external) := by
  have he := call.env
  have handler : KernelHandler w e sig := kernelHandler he
  have hw : valid w := seg1.ready.world
  have frame1 : Frame (fun p => Inputs p ∧ ¬ FamilyFiles.Scratch p) (view h).ram (view c1).ram := by
    refine Frame.trans ?_ (mt1.mem.mono fun _ hp => hp.1)
    rw [call1.mem]
    exact (chdirCallFrame _ _).mono fun p hp hx => hp.2 (Or.inl hx)
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps1 frame1
    seg1.ready
  have hm1 : restricted w c1.cpu.external :=
    steps1.fold (fun _ d => restricted w d.cpu.external) hm fun _ _ _ _ old _ hit =>
      old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨_,_,plan2⟩ := chdirResolveS (k := l1) call1 mt1 entry.proc handler inputs seg1.kernel hm1
  refine (RunGuardCold.Cost.bindVariable (S := fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ P c.cpu.external)
    ((pathTypedS b hw hm1 plan2).map (Q := RowStep w e sig b)
      fun _ _ _ _ _ hit => ⟨hw,.inr hit⟩) ?_).elim fun _ pl => ⟨_,pl⟩
  intro l2 c2 res
  have seg2 := FamilyFiles.resolveSegEnd b hw hm1 res
  obtain ⟨yP,post,mtP⟩ := res.result
  have pr : Kernel.Proofs.Direct.Present yP.ram := fun p hp => by
    rw [← mtP.mem p hp]
    exact res.ready.present p hp
  have active : memLoad h.cpu.external (fieldAddr i 688) 32 = 1 := by
    have inp := SlotModel.ProcessRun.proc_input i (off := 688) (n := 4) (by decide)
    change memLoad (view h).ram (fieldAddr i 688) 32 = 1
    rw [mt.mem.load (n := 32) inp,hd.mem,
      fresh.afterPush.frame.load (n := 32)
        (SlotModel.ProcessRun.call_outside_field i (off := 688) (by decide) (by decide))]
    change memLoad a.cpu.external (fieldAddr i 688) 32 = 1
    rw [ent.frame.load (n := 32) inp]
    exact (Direct.ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec ent.origin.runnable)
  exact chdirAfterIndex read swap drop prior active he rth entry (seg1.trans seg2) call1 mt1 post mtP pr

include read swap drop in
theorem chdirBodyIndex (prior : P h.cpu.external)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 16 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RowStep w e sig b) cost l h (fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        P c.cpu.external) := by
  have he := call.env
  have hw : valid w := rd.world
  have pc0 : (view h).pc = 0x204d20 := mt.pc.trans hd.pc
  have rth : FsRun.RuntimeTables w h.cpu.external := chdirEntryTables src ent fresh hd mt rd
  have first := followLeafV (sig := sig) (k := l) b (kernelHandler (sig := sig) he) rd kc
    (AvoidCert.atPc pc0 (ChdirReplay.Framed.chdirEnter (view h).regs (view h).flags
      (view h).ram entry.proc entry.sp entry.cap))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ P c.cpu.external)
    (first.map (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨hw,.inl hit⟩) (by
    rintro l1 c1 ⟨steps1,seg1,y1,call1,mt1⟩
    exact chdirFromCallIndex read swap drop prior src call pre ent hist fresh hd mt entry rth hm steps1 seg1 call1 mt1)
  exact ⟨_,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
