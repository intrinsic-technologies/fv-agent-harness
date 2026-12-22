import Kernel.Proofs.NicAdminSubmitEntry
import Kernel.Proofs.NicAdminAqOwner
import Kernel.Proofs.FlowCertAdminHeader
import Kernel.Proofs.EntryRestoreStringAdmin
import Kernel.Proofs.FlowCertOffer
import Kernel.Proofs.FlowCertEarlySpan
import Kernel.Proofs.FlowCertHostWait
import Kernel.Proofs.FlowCertProtectedCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Handoff FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {s a ret : Addr} {h i j : Nat} {cmd : ByteArray}
  {m : Ram} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem stableDma (m : Ram) {n : Nat} {p : Addr} (v : BitVec n)
    (ok : Inside Dma p (n/8)) : Frame (Resume.StableByte w) m (memStore m p v) := by
  have bound := ok.1
  exact Frame.afterWrite _ _ _ (.refl _) (by omega)
    (fun q hp lo hi => hp.2 (ok.2.2 q lo hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem stableHeader (m : Ram) (h : Nat) (op : BitVec 8) :
    Frame (Resume.StableByte w) m (header m h op) := by
  have id : Inside Dma (Tx.adminSqEntryAddr h) 2 := by
    simpa using (adminInside h).sub 0 2 (by decide)
  exact (stableDma m (BitVec.ofNat 16 h) id).trans
    (stableDma _ op ((adminInside h).sub 2 1 (by decide)))

structure BodyStart (w : InitialWorld) (e : PlatformEnv) (a : Addr)
    (h : Nat) (cmd : ByteArray) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209de0
  slot : c.cpu.GPR[0] = Tx.adminSqEntryAddr h
  index : c.cpu.GPR[1] = 1
  base : c.cpu.GPR[6] = 0x1601000
  ptr : c.cpu.GPR[7] = a
  tag : c.cpu.GPR[13] = bump h
  keep : KeepsRegs [0,1] b.cpu.GPR c.cpu.GPR
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  fields : AdminHeader h cmd b.cpu.external c.cpu.external
  body : ∀ k, 4 ≤ k → k < 64 →
    peek c.cpu.external (a + BitVec.ofNat 64 k) = some cmd[k]!
  flag : memLoad c.cpu.external (a+3) 8 = (cmd[3]! ||| 1).toBitVec
  quiet : FlowCert.AdminQuiet c

theorem Opened.afterHeader (pre : Opened w e s a ret h cmd z b)
    (buf : Inside Workspace a 64) (path : Span e sig (PC.protect (Guarded w e sig)) i b j c)
    (post : Live.Ready w e c) (back : DmaBacked c.cpu.external)
    (out : Header h cmd[2]!.toBitVec (view b) x) (mt : Matches x (view c))
    (fr : Frame (AdminKept w) x.ram c.cpu.external) (quiet : FlowCert.AdminQuiet c) :
    BodyStart w e a h cmd b c := by
  rw [out.ram] at fr
  have hw := post.cpu.world
  have stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external :=
    (stableHeader _ _ _).trans (fr.mono fun _ hp => .inl hp)
  have ready := ready_flow pre.ready post (path.map fun _ _ _ _ _ g => g.1.1) back
    (stable.mono fun _ hp => Inputs.stable hw (Inputs.tables hp))
  have regs : c.cpu.GPR = x.regs := mt.regs
  have keep : KeepsRegs [0,1] b.cpu.GPR c.cpu.GPR := by rw [regs]; exact out.keep
  refine ⟨ready,mt.pc.trans out.pc,by rw [regs,out.slot],by rw [regs,out.index],
    (keep 6 (by decide) (by decide)).trans pre.base,
    (keep 7 (by decide) (by decide)).trans pre.ptr,
    (keep 13 (by decide) (by decide)).trans pre.tag,keep,stable,
    .ofFrame (fr.mono fun _ hp => .inr hp),?_,?_,quiet⟩
  · intro k lo hi
    exact (stable _ (Inputs.stable hw (.inl (buf.byte k hi)))).trans (pre.body k lo hi)
  · exact (stable.load (n := 8) ((buf.sub 3 1 (by decide)).mono
      fun _ hp => Inputs.stable hw (.inl hp))).trans pre.flag

structure BodyEnd (w : InitialWorld) (e : PlatformEnv) (a : Addr)
    (h : Nat) (cmd : ByteArray) (b d : PlatformState) : Prop where
  ready : NicBar.Ready w e d
  pc : d.cpu.RIP = 0x209def
  base : d.cpu.GPR[6] = 0x1601000
  ptr : d.cpu.GPR[7] = a
  tag : d.cpu.GPR[13] = bump h
  keep : KeepsRegs [0,1,2] b.cpu.GPR d.cpu.GPR
  stable : Frame (Resume.StableByte w) b.cpu.external d.cpu.external
  flag : memLoad d.cpu.external (a+3) 8 = (cmd[3]! ||| 1).toBitVec
  copied : ∃ c, BodyStart w e a h cmd b c ∧ AdminCopied w e a h c d

theorem BodyStart.copy (pre : BodyStart w e a h cmd b c) (he : EnvValid c6iMetalLayout e)
    (buf : Inside Workspace a 64) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 75 i c
      (fun _ d => StringStep c d ∧ BodyEnd w e a h cmd b d) := by
  apply (adminCopyProtected (i := i) (sig := sig) he pre.ready.toReady pre.quiet
    pre.ready.dmaBacked pre.pc pre.slot pre.index pre.ptr buf).history.weaken
  rintro j d ⟨path,_,out⟩
  have steps := path.map (Q := Guarded w e sig) fun _ _ _ _ _ g => g.1
  have keep : KeepsRegs [0,1,2] b.cpu.GPR d.cpu.GPR :=
    (pre.keep.mono (by simp)).trans (out.regs.mono (by simp))
  refine ⟨StringStep.copied steps out,out.barReady pre.ready steps,out.pc,
    (out.regs 6 (by decide) (by decide)).trans pre.base,
    (out.regs 7 (by decide) (by decide)).trans pre.ptr,
    (out.regs 13 (by decide) (by decide)).trans pre.tag,keep,pre.stable.trans out.stable,
    ?_,c,pre,out⟩
  exact (out.stable.load (n := 8) ((buf.sub 3 1 (by decide)).mono
    fun _ hp => Inputs.stable pre.ready.cpu.world (.inl hp))).trans pre.flag

structure Posted (w : InitialWorld) (e : PlatformEnv) (h : Nat)
    (cmd : ByteArray) (b z : PlatformState) : Prop where
  ready : NicBar.Ready w e z
  pc : z.cpu.RIP = 0x209dfd
  keep : KeepsRegs [0,1,2] b.cpu.GPR z.cpu.GPR
  stable : Frame (Resume.StableByte w) b.cpu.external z.cpu.external
  wireBytes : AqBytes z.cpu.external h (wire h cmd)
  data : Frame AdminData b.cpu.external z.cpu.external

theorem BodyEnd.afterOwner (pre : BodyEnd w e a h cmd b d) (hh : h < 13)
    (path : Span e sig (PC.protect (Guarded w e sig)) i d j z)
    (post : Live.Ready w e z) (back : DmaBacked z.cpu.external)
    (out : Published h (cmd[3]! ||| 1).toBitVec (view d) x) (mt : Matches x (view z))
    (fr : Frame (AdminKept w) x.ram z.cpu.external) : Posted w e h cmd b z := by
  rw [out.ram] at fr
  have stable : Frame (Resume.StableByte w) d.cpu.external z.cpu.external :=
    (stableDma _ (cmd[3]! ||| 1).toBitVec ((adminInside h).sub 3 1 (by decide))).trans
      (fr.mono fun _ hp => .inl hp)
  have ready := ready_flow pre.ready post (path.map fun _ _ _ _ _ g => g.1.1) back
    (stable.mono fun _ hp => Inputs.stable post.cpu.world (Inputs.tables hp))
  obtain ⟨c,first,copy⟩ := pre.copied
  have wireData := first.fields.publish copy (by omega) first.body (.refl _)
    (fr.mono fun _ hp => .inr hp)
  have regs : z.cpu.GPR = x.regs := mt.regs
  refine ⟨ready,mt.pc.trans out.pc,?_,pre.stable.trans stable,wireData.1,wireData.2⟩
  rw [regs]
  exact pre.keep.trans (out.keep.mono (by simp))

end Kernel.Proofs.Direct.NicAdmin.Submit
