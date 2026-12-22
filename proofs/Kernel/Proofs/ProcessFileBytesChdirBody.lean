import Kernel.Proofs.ProcessFileBytesChdirFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Chdir
open ProcessOutside (ResolvePrefix)
open ProcessOutside.Cwd.Change (Proof lower)
open Kernel.Proofs.KernelObjects.Ramfs (inoSize inodeAddr_bounds fieldAddr_toNat)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open RunGuardCold.Fresh (HistKept SegEnd EndAt EndAtCwd)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoRefs inoNlink)
open SlotModel.FsRun.Paths
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem afterLookup (he : EnvValid c6iMetalLayout e) (rth : FsRun.RuntimeTables w h.cpu.external)
    (entry : SlotModel.FsRun.FamilyFiles.AllowedEntry i (view h)) (seg : SegEnd w e sig b l h l2 c)
    (prior : All e sig l h l2 c) {y1 x1 yP : View} (call1 : ChdirCall (view h).regs (view h).ram y1)
    (mt1 : Matches y1 x1) (post : SlotModel.FsRun.Resolve.Post x1 0x123fe40 0x204d4a yP)
    (mtP : Matches yP (view c)) (pr : Kernel.Proofs.Direct.Present yP.ram) :
    ∃ m, Resume.PlanCost e sig Step m l2 c (End w e sig b i l h) := by
  have back : ChdirBack (view h).regs yP := chdirBackOf call1 mt1 entry.ret post
  have fr := chdirFrameHY call1 mt1 post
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
    exact failPath he seg mtP prior fr r15 ((ProcessOutside.Cwd.Change.chdirErr back ok).weaken
      fun z ⟨u,hu,ur,um⟩ => ⟨u,hu,by rw [ur]; exact post.nonblocking,um,by rw [ur]⟩)
  have ino := (post.success ok).ino
  rw [r8] at ino
  rcases ino.symm with absent | small
  · exact failPath he seg mtP prior fr r15 ((ProcessOutside.Cwd.Change.chdirNoEntS back ok absent).weaken
      fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  obtain ⟨nn,hino,hn⟩ : ∃ nn, memLoad yP.ram (0x123ff04#64) 32 = BitVec.ofNat 32 nn ∧
      nn < 256 :=
    ⟨_,ofNat_toNat32 _,small⟩
  by_cases dir : ((0xf000 : BitVec 32) &&& memLoad yP.ram (inodeAddr nn + 16#64) 32) = 0x4000
  case neg =>
    exact failPath he seg mtP prior fr r15
      ((ProcessOutside.Cwd.Change.chdirNotDirS back ok hn hino dir).weaken
        fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  have perm := ProcessOutside.Cwd.Change.chdirToPermS back bxr ok hn hino dir
  by_cases yes : SlotModel.FsRun.Resolve.curSearch yP.ram nn (memLoad yP.ram (entryAddr i + 0x2bc) 32)
  case neg =>
    exact failPath he seg mtP prior fr r15 (perm.bind fun z hz =>
      (ProcessOutside.Cwd.Change.chdirNoSearchS back hz.1 yes).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,by rw [v0]; decide,vm,v15.trans hz.2⟩)
  obtain ⟨o,ho,hoo⟩ : ∃ o, memLoad yP.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o ∧ o < 256 :=
    ⟨_,ofNat_toNat32 _,oldY⟩
  have effS : ChdirEffect i (view h).ram (chdirStoreRam yP.ram i nn o) :=
    ChdirEffect.store fr pr hn hoo
  by_cases zero : o = 0
  · exact successPath (o := 256) he seg mtP prior effS (.inl rfl) r15 ((lower (mask 256) perm).bind fun z hz =>
      (keepZeroL back hz.1 yes hn ho hoo zero).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases used : inoId (chdirStoreRam yP.ram i nn o) o = 0
  · exact successPath (o := 256) he seg mtP prior effS (.inl rfl) r15 ((lower (mask 256) perm).bind fun z hz =>
      (keepUnusedL back hz.1 yes hn ho hoo zero used).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases held : inoRefs (chdirStoreRam yP.ram i nn o) o |||
      inoNlink (chdirStoreRam yP.ram i nn o) o = 0
  case neg =>
    exact successPath (o := 256) he seg mtP prior effS (.inl rfl) r15 ((lower (mask 256) perm).bind fun z hz =>
      (keepHeldL back hz.1 yes hn ho hoo zero used held).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  have rtS : FsRun.RuntimeTables w (chdirStoreRam yP.ram i nn o) := chdirStoreTables rtY pr hn hoo
  have lo := chdirFreeIndex rtS zero held
  have ch := chdirFreeChange lo hoo rtS.boot.fs
  have eff := effS.release ch hoo
  exact successPath (o := o) he seg mtP prior eff
    (.inr (SlotModel.FsRecovery.Close.clearSlot_size _ hoo)) r15 ((lower (mask o) perm).bind fun z hz =>
    (freeOldL back hz.1 yes hn ho hoo zero used held rtS.boot.fs
      (by decide)).weaken
      fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)

theorem lookup (resolve : ResolvePrefix) {rs : Regs} {m : Ram} {y1 : View} {a1 : PlatformState}
    (cl : ChdirCall rs m y1) (mt : Matches y1 (view a1)) (proc : rs[7] = entryAddr i)
    (handler : SlotModel.KernelHandler w e sig) (inputs : SlotModel.FsRun.FamilyFiles.ResolveInputs w e i a1)
    (ks : SlotModel.KernelState a1) (hm : restricted w a1.cpu.external) :
    ∃ cost, Resume.PlanCost e sig Step cost k a1
      (fun t c => SlotModel.FsRun.Resolve.CallResult w e sig k a1 0x123fe40 0x204d4a t c ∧
        All e sig k a1 t c) := by
  have target : memLoad (view a1).ram 0x123fef8 64 = 0x204d4a := by
    have e1 : memLoad (view a1).ram 0x123fef8 64 = memLoad y1.ram 0x123fef8 64 :=
      mt.mem.load (by direct_bounds)
    rw [e1,cl.mem]
    exact chdirCallRam_call rs m
  obtain ⟨cost,_,plan⟩ := resolve (k := k) (s := 0x123fe40) (ret := 0x204d4a)
    handler inputs.ready ks hm (mt.pc.trans cl.pc)
    (by rw [mt.regs]; exact cl.sp) ⟨by decide,by decide⟩ target
    (by rw [mt.regs]; exact cl.proc.trans proc)
    (by rw [mt.regs,cl.path]; exact ⟨by decide,by decide⟩)
    inputs.layout inputs.tree inputs.back inputs.slot
    (by rw [mt.regs,cl.name]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,cl.name,cl.path]; decide)
    (by constructor <;> simp only [mt.regs,cl.dir,cl.ino] <;> decide)
    (by decide) inputs.cwd inputs.parents
  refine ⟨cost,(plan.history.map (Q := Step) fun _ _ _ _ _ hit => hit.priv).weaken ?_⟩
  rintro t c ⟨span,_,result⟩
  exact ⟨result.original,fun u => span.map fun _ _ _ _ _ hit =>
    Region.ofFrames hit.2 (hit.pool inputs.ready.world) u⟩

theorem fromCall (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y) (hd : SlotModel.SysTransition.Handler y 16 0x200cae x)
    (mt : Matches x (view h)) (entry : SlotModel.FsRun.FamilyFiles.AllowedEntry i (view h))
    (rth : FsRun.RuntimeTables w h.cpu.external) (hm : restricted w h.cpu.external)
    {c1 : PlatformState} (steps1 : Span e sig (SlotModel.KernelChecked w e sig) l h l1 c1)
    (seg1 : SegEnd w e sig b l h l1 c1) (first : All e sig l h l1 c1) {y1 : View}
    (call1 : ChdirCall (view h).regs (view h).ram y1) (mt1 : Matches y1 (view c1)) :
    ∃ m, Resume.PlanCost e sig Step m l1 c1 (End w e sig b i l h) := by
  have he := call.env
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler he
  have hw : valid w := seg1.ready.world
  have frame1 : Frame (fun p => Inputs p ∧ ¬ SlotModel.FsRun.FamilyFiles.Scratch p) (view h).ram (view c1).ram := by
    refine Frame.trans ?_ (mt1.mem.mono fun _ hp => hp.1)
    rw [call1.mem]
    exact (chdirCallFrame _ _).mono fun p hp hx => hp.2 (Or.inl hx)
  have inputs := SlotModel.FsRun.FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps1 frame1
    seg1.ready
  have hm1 : restricted w c1.cpu.external :=
    steps1.fold (fun _ d => restricted w d.cpu.external) hm fun _ _ _ _ old _ hit =>
      old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨_,plan2⟩ := lookup (k := l1) resolve call1 mt1 entry.proc handler inputs seg1.kernel hm1
  refine (RunGuardCold.Cost.bindVariable (S := End w e sig b i l h)
    plan2 ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l2 c2 ⟨res,second⟩
  have seg2 := SlotModel.FsRun.FamilyFiles.resolveSegEnd b hw hm1 res
  obtain ⟨yP,post,mtP⟩ := res.result
  have pr : Kernel.Proofs.Direct.Present yP.ram := fun p hp => by
    rw [← mtP.mem p hp]
    exact res.ready.present p hp
  exact afterLookup he rth entry (seg1.trans seg2)
    (fun u => (first u).trans (second u)) call1 mt1 post mtP pr

theorem body (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y) (hd : SlotModel.SysTransition.Handler y 16 0x200cae x)
    (mt : Matches x (view h)) (entry : SlotModel.FsRun.FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig Step cost l h (End w e sig b i l h) := by
  have he := call.env
  have pc0 : (view h).pc = 0x204d20 := mt.pc.trans hd.pc
  have rth : FsRun.RuntimeTables w h.cpu.external := chdirEntryTables src ent fresh hd mt rd
  have first := follow (k := l) b (SlotModel.kernelHandler (sig := sig) he) rd kc
    (.refl _) (lower (mask 256) (AvoidCert.atPc pc0
      (ProcessOutside.Cwd.Change.chdirEnter (view h).regs (view h).flags (view h).ram entry.proc entry.sp entry.cap)))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := End w e sig b i l h)
    first (by
      rintro l1 c1 ⟨steps1,seg1,kept,y1,call1,mt1⟩
      exact fromCall resolve src call pre ent hist fresh hd mt entry rth hm steps1 seg1
        (fun u => kept u (Nat.ne_of_lt u.isLt)) call1 mt1)
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Chdir
