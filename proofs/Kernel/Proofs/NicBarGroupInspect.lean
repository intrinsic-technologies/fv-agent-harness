import Kernel.Proofs.NicBarGroupRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (checkedCost)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure GroupSpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  string : StringStep x y
  path : Span e sig (NicExec.Quiet w e sig) i x j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {start pc test more stop : Addr} {op : UInt8} {h i j k n : Nat} {up : Bool}
  {b x y z : PlatformState} {Q : View → Prop}

theorem GroupSpan.rx (post : GroupSpan w e sig i x j y) (rx : RunService.BootRx e sig b i x) :
    RunService.BootRx e sig b j y :=
  rx.quiet post.path (post.frame.mono fun _ hp =>
    Inputs.stable post.ready.cpu.world (RunService.counter_input hp))

theorem GroupSpan.trans (a : GroupSpan w e sig i x k z) (c : GroupSpan w e sig k z j y) :
    GroupSpan w e sig i x j y :=
  ⟨c.ready,a.frame.trans c.frame,a.string.trans c.string,a.path.trans c.path⟩

theorem groupRegisters (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (cert : PC.Guard n (view x) (LoaderBoundary.KeepsDirection (view x) Q))
    (same : ∀ u, Q u → u.ram = x.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) n i x
      (fun j y => GroupSpan w e sig i x j y ∧ ∃ u, Q u ∧ Matches u (view y)) := by
  have run := StringStep.guarded (sig := sig) (i := i) he ready.toReady cert
  apply (run.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ checked => ⟨.inl checked.1,checked.2⟩)).weaken
  rintro j y ⟨path,_,str,post,u,out,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  rw [same u out] at fr
  have tables := fr.mono (Q := BootPT.area) fun _ hp =>
    Inputs.stable ready.cpu.world (Inputs.tables hp)
  exact ⟨⟨NicAdmin.ready_quiet ready post quiet tables,fr,str,quiet⟩,u,out,mt⟩

theorem GroupRoute.inspect (code : GroupRoute start pc test more stop op)
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (a : GroupInput start op h up x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) (checkedCost x.cpu.GPR) i x
      (fun j y => GroupSpan w e sig i x j y ∧ GroupChoice pc test op h up x y) := by
  obtain ⟨p,early,sites⟩ := code.code
  have group : x.cpu.GPR[9].toNat < 65536 := by
    rw [a.group]
    exact (ramReadU16 x.cpu.external (eventDst h)).toBitVec.isLt
  have idx : x.cpu.GPR[7].toNat < 16 := by rw [a.index]; omega
  have cert := LinkChecks.validate (x := view x) early sites a.ip group idx
  apply (groupRegisters (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.1.ram)).weaken
  rintro j y ⟨part,v,⟨out,reject⟩,mt⟩
  exact ⟨part,code.classify a (a.state.throughQuiet part.path).1 out reject mt⟩

end Kernel.Proofs.Direct.NicBar
