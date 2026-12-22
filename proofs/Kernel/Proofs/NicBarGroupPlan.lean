import Kernel.Proofs.NicBarGroupInspect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (Tail Output accepted)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

omit [Kernel.Proofs.NetworkConfig] in
theorem groupRejectGuard {store join test more stop : Addr} {op : UInt8} {d : BitVec 8}
    {v : View} (sites : Tail store join test more stop op d)
    (pc : v.pc = test) (si : v.regs[6] = 0) :
    PC.Guard 2 v (LoaderBoundary.KeepsDirection v (Output stop v.regs v.ram)) := by
  apply payloadAt pc
  refine .issue (payloadSite sites.check (by decide) (by decide)) rfl trivial (fun _ => .nil) fun q => ?_
  let b := v.regs[6].setWidth 8
  change PC.Guard 1 ⟨test+3,v.regs,(testSpec (oracleBit q.oracle) b b).store v.flags,v.ram⟩ _
  have branch := payloadSite sites.branch (show 0 < 2 by decide)
    (show (some 0x74 : Option UInt8) ≠ some 0x55 by decide)
  refine .issue branch rfl ?_ (fun _ => .nil) fun _ =>
    .done ⟨⟨?_,rfl,rfl⟩,dfBit_store (testSpec (oracleBit q.oracle) b b) v.flags⟩
  · change _ → (test+3+2+d.signExtend 64).toNat < 2^30
    rw [sites.taken]
    exact fun _ => sites.finalLow
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
        ((testSpec (oracleBit q.oracle) b b).store v.flags)) then
        test+3+2+d.signExtend 64 else test+3+2) = stop
    have zero : b = 0 := congrArg (fun r : Addr => r.setWidth 8) si
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,zero,ite_true,sites.taken]

structure GroupResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc test more stop : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  string : StringStep x y
  control : ControlRun h up e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  path : ∃ k z, GroupSpan w e sig i x k z ∧ GroupChoice pc test op h up x z ∧
    ((y.cpu.RIP = stop ∧ y.cpu.GPR = z.cpu.GPR ∧ GroupSpan w e sig k z j y) ∨
      (y.cpu.RIP = more ∧ y.cpu.GPR = accepted op z.cpu.GPR ∧
        ((GroupSpan w e sig k z j y ∧ ramReadU16 z.cpu.external (eventDst h) ≠ 0 ∧
            EventState (h+1) up y) ∨
          PayloadPass w e sig pc more op h up k z j y)))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {start pc test more stop : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
  {b x y : PlatformState}

theorem GroupResult.rx (post : GroupResult w e sig pc test more stop op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  obtain ⟨k,z,early,_,rest⟩ := post.path
  have mid := early.rx rx
  rcases rest with ⟨_,_,tail⟩|⟨_,_,(⟨tail,_⟩|link)⟩
  · exact tail.rx mid
  · exact tail.rx mid
  · exact link.rx mid

theorem GroupRoute.plan (code : GroupRoute start pc test more stop op)
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (a : GroupInput start op h up x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (GroupResult w e sig pc test more stop op h up i x) := by
  apply (code.inspect (i := i) (sig := sig) he ready a).plan.bind
  rintro k z ⟨part,choice⟩
  obtain ⟨run,paid⟩ := a.state.throughQuiet part.path
  obtain ⟨d,tail⟩ := code.tail
  rcases choice.route with ⟨ip,_⟩|pre|⟨ip,_,other,advanced⟩
  · have cert := groupRejectGuard (v := view z) tail ip choice.si
    apply (groupRegisters (sig := sig) (i := k) he part.ready cert (fun _ out => out.2.2)).plan.weaken
    rintro j y ⟨finish,u,⟨rip,regs,_⟩,mt⟩
    obtain ⟨last,credits⟩ := run.state.throughQuiet finish.path
    exact ⟨finish.ready,part.string.trans finish.string,run.trans last,credits.trans paid,
      k,z,part,choice,.inl ⟨mt.pc.trans rip,mt.regs.trans regs,finish⟩⟩
  · apply (code.payload.planString (sig := sig) (i := k) he part.ready pre).plan.weaken
    rintro j y ⟨str,pass⟩
    exact ⟨pass.ready,part.string.trans str,run.trans pass.control,pass.credits.trans paid,
      k,z,part,choice,.inr ⟨pass.next,pass.regs,.inr pass⟩⟩
  · have cert := guardedSuccessString (v := view z) tail ip choice.si
    apply (groupRegisters (sig := sig) (i := k) he part.ready cert (fun _ out => out.2.2)).plan.weaken
    rintro j y ⟨finish,u,⟨rip,regs,_⟩,mt⟩
    obtain ⟨last,credits⟩ := run.state.throughQuiet finish.path
    exact ⟨finish.ready,part.string.trans finish.string,run.trans last,credits.trans paid,
      k,z,part,choice,.inr ⟨mt.pc.trans rip,mt.regs.trans regs,.inl
        ⟨finish,other,(advanced.throughQuiet finish.path).1.state⟩⟩⟩

end Kernel.Proofs.Direct.NicBar
