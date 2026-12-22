import Kernel.Proofs.ProcessOutRenameResolveWalk

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace ResolveCopy

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {k n : Nat} {s ret : Addr} {i : Fin 16}
  {x : View} {Q : View → Prop}

def kept (p : Addr) : Prop := StackCopy.PhysKeep p ∨ Direct.FsRun.Metadata p

omit [Kernel.Proofs.NetworkConfig] in
theorem stack (p : Addr) (hp : kept p) : ¬ StackCopy.KStack p := by
  rcases hp with old | metaBytes
  · exact fun h => StackCopy.PhysKeep.stack_off h old
  unfold Direct.FsRun.Metadata Window at metaBytes
  unfold StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem path {u : Addr} (buf : Buffer u) (l : Nat) (hl : l < 256) : ¬ kept (u + bump l) := by
  rintro (old|metaBytes)
  · exact pathOff buf l hl old
  have h : (u + bump l).toNat = u.toNat+l := addr_sum _ l (by have := buf.2; omega)
  unfold Direct.FsRun.Metadata Window at metaBytes
  unfold Buffer at buf
  omega

theorem pause {o : StepObs} (h : SlotModel.HighCert.KernelPauseStep w e sig k a b o) :
    SlotModel.HighCert.StoresAvoid kept e sig k a := by
  rintro q v mem (old|metaBytes)
  · exact physPause h q v mem old
  have inside := h.high.stores q v mem
  rw [InterruptFrame.inside] at inside
  unfold Direct.FsRun.Metadata Window at metaBytes
  omega

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a b o => CopyTickS w e sig j a b o ∧ Frame Direct.FsRun.Metadata a.cpu.external b.cpu.external

abbrev Track (w : InitialWorld) :=
  SlotModel.HighCert.ATrackS w True kept (fun _ => False) (fun _ _ => False)

theorem follow (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (seg : KernelState b) (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (stable : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (cert : Track w n x Q) :
    Resume.PlanCost e sig (Tick w e sig) n k b
      (fun _ => SlotModel.HighCert.KernelResult (fun _ => False) w e b Q) := by
  have plan := SlotModel.HighCert.ATrackS.follow (i := k) cert (fun _ _ h => h.elim) handler ready seg
    same stable Direct.HighCert.Policy.none trivial (fun q => pause q)
  refine (plan.map (Q := Tick w e sig) ?_).weaken fun h => h.2
  intro t a c o edge hit
  have step := hit.1.1.1
  obtain ⟨⟨priv,avoid⟩,skip,mx⟩ := hit.1.1.2.1
  refine ⟨⟨⟨⟨⟨step,⟨⟨priv,fun p v mem hp => avoid p v mem (.inl hp)⟩,skip,mx⟩⟩,hit.1.2⟩,hit.2⟩,
    fun hb actual => SlotModel.HighCert.SlotEdgeK.protected hb actual edge hit.1.1.2.2 trivial⟩,?_⟩
  have miss : SlotModel.HighCert.StoresAvoid Direct.FsRun.Metadata e sig t a :=
    fun p v mem hp => avoid p v mem (.inr hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays miss
  refine fr.trans (device_frame_on step.edge ret step.trace.dma
    (SysTransition.trace_bar step.trace) ?_)
  intro p hp nic
  unfold NicMemory at nic
  rw [nic_addr ready.world] at nic
  change DeviceSafe p at nic
  unfold DeviceSafe at nic
  unfold Direct.FsRun.Metadata Window at hp
  omega

theorem plan (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e a)
    (seg : KernelState a) (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc Direct.FsRun.lm i) (buf : Buffer (view a).regs[2])
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0) :
    ∃ m, Resume.PlanCost e sig (Tick w e sig) (17+m) k a
      (fun _ => SlotModel.HighCert.KernelResult (fun _ => False) w e a (Copied (view a) s ret)) := by
  apply RunGuardCold.Cost.bindVariable (follow (k := k) handler ready seg
    (.refl _) (.refl _) (StackCopy.UserCopy.Str.entryTameS pc sp st stack))
  rintro j b ⟨rd,ks,keep,data,y,called,same,stable⟩
  obtain ⟨l,_,run⟩ := StackCopy.UserCopy.Str.copiedTameS (w := w) (C := True)
    (D := fun _ => False) (J := fun _ _ => False) called st target caller buf layout tree back
    (fun _ => slot) stack (path buf)
  refine ⟨l,(follow (k := j) handler rd ks same stable run).weaken ?_⟩
  rintro _ _ ⟨rd',ks',keep',data',post⟩
  exact ⟨rd',ks',keep.trans keep',data.trans data',post⟩

end ResolveCopy

theorem resolvePrefix : ResolvePrefix := by
  intro w e sig a k s ret i handler ready seg hm pc sp st target caller buf layout tree back slot
    name sep out low cwdOk parents
  obtain ⟨m,pre⟩ := ResolveCopy.plan (k := k) handler ready seg pc sp st target
    caller buf layout tree back slot
  suffices ∃ l, Resume.PlanCost e sig (ResolveTick w e sig) (17+m+l) k a
      (Linked.CallResult w e sig k a s ret) by
    obtain ⟨l,run⟩ := this
    exact ⟨17+m+l,by omega,run⟩
  apply RunGuardCold.Cost.bindVariable (pre.history.map (Q := ResolveTick w e sig)
    fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩)
  rintro j b ⟨span,_,rd,ks,keep,data,y,copy,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨l,walk⟩ := ResolveWalk.Checked.SlotModel.FsRun.Resolve.Linked.Copied.resolve
    copy st buf name sep out low caller cwdOk parents
  have tail := Registry.PC.Avoid.followOther (i := j) ResolveWalk.input handler
    rd.toReady ks walk same.direct
  refine ⟨l,(tail.history.map (Q := ResolveTick w e sig) ?_).weaken ?_⟩
  · intro _ _ _ _ _ hit
    exact ⟨.inr (ResolveWalk.step hit).1,(ResolveWalk.step hit).2⟩
  rintro l' c ⟨path,_,ready',seg',keep',data',_,post⟩
  have prior := path.map (Q := WalkTick w e sig)
    fun _ _ _ _ _ hit => walkKept (ResolveWalk.step hit).1
  exact ⟨ready',seg',keep.trans keep',data.trans data',walkRestricted prior hb,post,j,b,old,prior⟩

end Kernel.Proofs.Direct.ProcessOutside
