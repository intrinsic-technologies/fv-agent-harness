import Kernel.Proofs.RunGuardHostWatch
import Kernel.Proofs.NicAdminSubmitReturned
import Kernel.Proofs.NicExecAttrFailed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry KeyHandoff NicAdmin.Submit EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d : PlatformState} {i k j l : Nat} {p : Addr}

theorem HostArmed.start (h : HostArmed w e sig b i x j z) :
    x.cpu.GPR[5] = 0x123ffd0 ∧ ∃ u a, NicExec.AdminStart w e sig u a i x := by
  obtain ⟨⟨_,_,_,_,_,_,out,post,_⟩,_,_,_,_,_,_,_⟩ := h.reset.post
  rcases post.exit with ⟨branch,pc⟩ | ⟨_,_,_,_,_,report⟩
  · rcases branch.exit with ⟨u,a,_,res,_,_,_,_,start⟩ | ⟨_,_,fail⟩
    · have bp := (res.regs 5 (by decide) (by decide)).trans out.boot.read.setup.bp
      exact ⟨(start.regs 5 (by decide) (by decide)).trans bp,u,a,start⟩
    · exact absurd (pc.symm.trans fail) (by decide)
  obtain ⟨_,y,host,_,_,_⟩ := h.first
  have ret : memLoad y.cpu.external 0x123fe88 64 = memLoad x.cpu.external 0x123fe88 64 := by
    apply host.call.frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨NicExec.protectedOfWorkspace host.call.ready.cpu.world ?_,?_⟩
    · unfold Workspace
      omega
    · unfold Window
      omega
  exact absurd (host.call.saved.ret.symm.trans (ret.trans report.ret)) (by decide)

def AdminFixed (w : InitialWorld) (p : Addr) : Prop :=
  nicFixed w p ∨ Window 0x123ffa8 56 p ∨ Window 0x62a9d8 8 p ∨ Window 0x62a9e4 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminFixed.bounds (hw : valid w) (hp : AdminFixed w p) :
    NicAdmin.Protected w p ∧ ¬ Window 0x123fcf8 0x2a0 p ∧ ¬ Window 0x62a9e0 2 p := by
  rcases hp with hp | hp
  · refine ⟨⟨hp.1,hp.2.1⟩,?_⟩
    have stack := hp.2.2.1
    have data := hp.2.2.2
    unfold Window at stack data ⊢
    omega
  · refine ⟨NicExec.protectedOfWorkspace hw ?_,?_⟩
    · unfold Window at hp
      unfold Workspace
      omega
    · unfold Window at hp ⊢
      omega

omit [Kernel.Proofs.NetworkConfig] in
theorem hostKept (hw : valid w) (hp : AdminFixed w p ∨ NicExec.AttrReturn.Outer p) :
    ReturnKept w 0x123fd58 0x123fe20 0x123fda0 p := by
  have safe : NicAdmin.Protected w p ∧ ¬ Window 0x123fcf8 0x168 p ∧ ¬ Window 0x62a9e0 2 p := by
    rcases hp with fixed | outer
    · obtain ⟨prot,stack,data⟩ := fixed.bounds hw
      refine ⟨prot,?_,data⟩
      unfold Window at stack ⊢
      omega
    · unfold NicExec.AttrReturn.Outer Window at outer
      refine ⟨NicExec.protectedOfWorkspace hw ?_,?_⟩
      · unfold Workspace
        omega
      · unfold Window
        omega
  obtain ⟨prot,gap,data⟩ := safe
  refine ⟨prot,?_,⟨?_,?_⟩,?_,data⟩
  · change ¬ Window 0x123fcf8 96 p
    unfold Window at gap ⊢
    omega
  · change ¬ Window 0x123fe20 2 p
    unfold Window at gap ⊢
    omega
  · rintro rfl
    exact gap (by unfold Window; decide)
  · change ¬ Window 0x123fda0 64 p
    unfold Window at gap ⊢
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem attrKept (hw : valid w) (hp : AdminFixed w p ∨ Window 0x123fe60 48 p) :
    ReturnKept w 0x123fd58 0x123ff18 0x123fe98 p := by
  have safe : NicAdmin.Protected w p ∧
      (¬ Window 0x123fcf8 0x2a0 p ∨ Window 0x123fe60 48 p) ∧ ¬ Window 0x62a9e0 2 p := by
    rcases hp with fixed | saved
    · obtain ⟨prot,stack,data⟩ := fixed.bounds hw
      exact ⟨prot,.inl stack,data⟩
    · refine ⟨NicExec.protectedOfWorkspace hw ?_,.inr saved,?_⟩
      · unfold Window at saved
        unfold Workspace
        omega
      · unfold Window at saved ⊢
        omega
  obtain ⟨prot,gap,data⟩ := safe
  refine ⟨prot,?_,⟨?_,?_⟩,?_,data⟩
  · change ¬ Window 0x123fcf8 96 p
    unfold Window at gap ⊢
    omega
  · change ¬ Window 0x123ff18 2 p
    unfold Window at gap ⊢
    omega
  · rintro rfl
    rcases gap with outside | saved
    · exact outside (by unfold Window; decide)
    · exact absurd saved (by unfold Window; decide)
  · change ¬ Window 0x123fe98 64 p
    unfold Window at gap ⊢
    omega

structure AdminCaller (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (d : PlatformState) : Prop where
  caller : ∃ p q a t, Ramfs.Returned w e sig b p q a ∧ 62 ≤ t ∧ t+10+Paging.cost ≤ q ∧
    BeforeReport w e sig b t l d ∧ NicExec.Saved a.cpu.GPR d.cpu.external
  ready : NicBar.Ready w e d
  ramfs : Ramfs.Ready w d.cpu.external
  files : BootFiles w d.cpu.external
  strings : StringReady d
  tables : UserRun.TableFrame b d
  off : memLoad d.cpu.external 0x62a9d8 32 = 0
  code : memLoad d.cpu.external 0x62a9dc 32 = 1
  counters : NicExec.Counters d.cpu.external

theorem callerAtHost (hb : Booted pin w e b) (host : PortCodec.AtHost w e sig b i x k y) :
    AdminCaller w e sig b k y := by
  obtain ⟨p,q,a,t,ret,lo,hi,state⟩ := host.state
  exact ⟨⟨p,q,a,t,ret,lo,hi,state.report,state.words.saved⟩,host.call.ready,host.ramfs,
    host.files,host.strings,host.tables hb,state.words.off,state.words.code,state.words.counters⟩

theorem AdminCaller.read (h : AdminCaller w e sig b k y)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k y l d)
    (ready : NicBar.Ready w e d) (str : StringStep y d)
    (fr : Frame (AdminFixed w) y.cpu.external d.cpu.external) : AdminCaller w e sig b l d := by
  obtain ⟨p,q,a,t,ret,lo,hi,pre,saved⟩ := h.caller
  have hw := ready.cpu.world
  have fixed : Frame (nicFixed w) y.cpu.external d.cpu.external := fr.mono fun _ => Or.inl
  have next := pre.read (path.map fun _ _ _ _ _ step => step.1) ready fixed
  have area : Inside (AdminFixed w) 0x62a9d8 8 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inr (.inl ⟨lo,hi⟩))⟩
  exact ⟨⟨p,q,a,t,ret,lo,hi,next,saved.frame (fr.mono fun _ hp => .inr (.inl hp))⟩,
    ready,h.ramfs.nic hw fixed,h.files.nic hw fixed,str.ready h.strings,
    h.tables.trans (fixed.mono fun _ => Gdt.fixed hw),
    (fr.load (a := 0x62a9d8) (n := 32) (area.sub 0 4 (by decide))).trans h.off,
    (fr.load (a := 0x62a9dc) (n := 32) (area.sub 4 4 (by decide))).trans h.code,
    h.counters.frame (fr.mono fun _ hp => .inr (.inr (.inr hp)))⟩

end Kernel.Proofs.Direct.RunGuardCold
