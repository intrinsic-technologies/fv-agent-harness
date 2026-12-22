import Kernel.Proofs.NicBarEmptyEvidence

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Empty
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Start (h : Nat) (x : PlatformState) : Prop where
  pc : x.cpu.RIP = 0x2093e8
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  count : x.cpu.GPR[0].toNat = h
  bp : x.cpu.GPR[5] = 0x123ffd0
  word : memLoad x.cpu.external 0x123ffa4 32 = 1

structure Sample (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (h : Nat) (i : Nat) (x : PlatformState) (l : Nat) (z : PlatformState) : Prop where
  pc : z.cpu.RIP = 0x2093f6
  ready : Ready w e z
  keep : KeepsRegs [1] x.cpu.GPR z.cpu.GPR
  string : StringStep x z
  frame : Frame (Resume.StableByte w) x.cpu.external z.cpu.external
  path : ∃ k a, GroupSpan w e sig i x k a ∧ NicAdmin.LoadResult w e sig 0x2093f0 op k a l z
  last : ∃ t s o, i+3 ≤ t ∧ l = t+1 ∧ GroupSpan w e sig i x t s ∧ AtLoad h s ∧
    NicAdmin.LoadWitness w e sig 0x2093f0 op t s z o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z a : PlatformState} {h i j k l : Nat} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Start.addresses (pre : Start h x) (regs : a.cpu.GPR = address x.cpu.GPR) :
    a.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase ∧ a.cpu.GPR[1].toNat = 64 * (h%16) := by
  rw [regs,address_keep _ 15 (by decide) (by decide),address_index,pre.count]
  exact ⟨pre.base,rfl⟩

theorem Start.sample (pre : Start h x) (ready : Ready w e x)
    (lo : i+3 ≤ k) (part : GroupSpan w e sig i x k a) (regs : a.cpu.GPR = address x.cpu.GPR)
    (read : NicAdmin.LoadResult w e sig 0x2093f0 op k a l z) :
    Sample w e sig h i x l z := by
  obtain ⟨t,s,o,rfl,pauses,mt,fr,wit⟩ := read.last
  have atRead : s.cpu.GPR = address x.cpu.GPR := mt.regs.trans regs
  obtain ⟨base,index⟩ := pre.addresses (a := s) atRead
  obtain ⟨pc,result⟩ := sampleLoad wit base index
  have path := part.path.trans (pauses.map fun _ _ _ _ _ pause => pause.quiet)
  have frame := part.frame.trans fr
  have inputs := frame.mono (Q := Inputs) fun _ hp => Inputs.stable ready.cpu.world hp
  have tables := inputs.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have early : GroupSpan w e sig i x t s := by
    refine ⟨NicAdmin.ready_quiet ready wit.before path tables,frame,part.string.trans ?_,path⟩
    apply StringStep.through pauses
    intro _ _ _ _ irq
    cases irq with
    | enter pre trip => exact StringStep.pause (.enter pre trip)
    | leave trip => exact StringStep.leave trip
  have cursor : AtLoad h s := by
    have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
    refine ⟨base,index,?_,?_,(inputs.load (n := 32) hit).trans pre.word⟩
    · rw [atRead,address_keep _ 0 (by decide) (by decide),pre.count]
    · rw [atRead,address_keep _ 5 (by decide) (by decide),pre.bp]
  have le := pauses.fold (fun j _ => i+3 ≤ j) lo (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  refine ⟨pc,NicAdmin.ready_load part.ready read,?_,part.string.trans (StringStep.load read
    (fun _ _ => rfl)),part.frame.trans read.frame,⟨k,a,part,read⟩,t,s,o,le,rfl,early,cursor,wit⟩
  intro n hn free
  rw [result,Vector.getElem_set_ne _ _ (by simp at free; omega),atRead,address_keep _ n hn free]

theorem samplePlan (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (pre : Start h x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 4 i x
      (Sample w e sig h i x) := by
  have cert := indexGuard (v := view x) pre.pc
  apply (groupRegisters (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).history.bind (m := 1)
  rintro k a ⟨_,lo,part,v,⟨pc,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := pre.addresses (a := a) (mt.regs.trans regs)
  have load := NicAdmin.ip2093f0.planPC (i := k) (sig := sig) he part.ready.toReady
    part.ready.dmaBacked (mt.pc.trans pc) (loadGuard base index) (by decide)
  exact (load.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).weaken
      (fun read => pre.sample ready lo part (mt.regs.trans regs) read)

structure Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (h : Nat) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = 0x208ed0 ∨ y.cpu.RIP = 0x209407
  keep : KeepsRegs [0,1] x.cpu.GPR y.cpu.GPR
  string : StringStep x y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  path : ∃ l z, Sample w e sig h i x l z ∧ Test w e sig l z j y

theorem plan (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (pre : Start h x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 9 i x
      (Result w e sig h i x) := by
  apply (samplePlan (i := i) (sig := sig) he ready pre).bind (m := 5)
  intro l z load
  apply (testPlan (i := l) (sig := sig) he load.ready load.pc).weaken
  intro j y out
  refine ⟨out.ready,?_,?_,load.string.trans out.string,load.frame.trans out.frame,l,z,load,out⟩
  · rw [out.next]
    unfold dest
    split
    · exact .inl rfl
    · exact .inr rfl
  · rw [out.regs]
    exact (load.keep.mono (by intro n hn; simp at hn ⊢; exact .inr hn)).trans (compared_keep _)

theorem Result.rx (out : Result w e sig h i x j y) (rx : RunService.BootRx e sig b i x) :
    RunService.BootRx e sig b j y := by
  obtain ⟨_,_,read,test⟩ := out.path
  obtain ⟨_,_,before,load⟩ := read.path
  exact test.toGroupSpan.rx ((before.rx rx).load load)

theorem Result.control (out : Result w e sig h i x j y) (state : EventState h up x) :
    ControlRun h up e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  obtain ⟨_,_,read,test⟩ := out.path
  obtain ⟨_,_,before,load⟩ := read.path
  obtain ⟨a,pa⟩ := state.throughQuiet before.path
  obtain ⟨c,pc⟩ := a.state.load load
  obtain ⟨d,pd⟩ := c.state.throughQuiet test.path
  exact ⟨a.trans (c.trans d),pd.trans (pc.trans pa)⟩

theorem Result.observation (out : Result w e sig h i x j y) (state : EventState h up x)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i)
    (ok : y.cpu.RIP = 0x209407) :
    ∃ t l, i+3 ≤ t ∧ t < l ∧ j = l+1 ∧ GroupSpan w e sig i x t (traceWith e sig b t) ∧
      EmptySample (traceWith e sig b) t h ∧ EmptyBranch (traceWith e sig b) l h ∧
      (traceWith e sig b t).nic.dev.ctrl.produced = h ∧
      Span e sig (RunService.NoDoorbell e sig) t (traceWith e sig b t) j y := by
  obtain ⟨_,_,read,test⟩ := out.path
  obtain ⟨t,s,o,lo,rfl,before,atLoad,wit⟩ := read.last
  obtain ⟨covered,atT,_⟩ := before.path.traced actual cov
  obtain ⟨l,lt,last,sample,branch,count,path⟩ :=
    atLoad.observation wit atT covered (state.throughQuiet before.path).1.state test ok
  exact ⟨t,l,lo,lt,last,atT.symm ▸ before,sample,branch,atT.symm ▸ count,atT.symm ▸ path⟩

end Kernel.Proofs.Direct.NicBar.Empty
