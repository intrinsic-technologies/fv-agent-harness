import Kernel.Proofs.FamilyFilesDentsEffects
import Kernel.Proofs.VisitMkdirDispatch
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.FsRun (TableBytes)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a : PlatformState} {k j l : Nat} {rs : Direct.ProcessRun.Regs}
    {m : Ram} {n : BitVec 16} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem dentsFilterKeep {p : Addr} (hp : Window 0x62a9c0 22 p) : dentsKeep p := by
  unfold Window at hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold Scratch Window
  omega

def DentsEndF (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
    Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsCopied.finishF (a : DentsCopied rs m n j x) (bound : j ≤ 56) (valid : Fcntl.Valid n) :
    ∃ cost r data, r ≠ KernelObjects.Dispatch.kBlock ∧ Frame (Window 0x62a9c0 22) x.ram data ∧
      DentsCert cost x (StatReturn rs data r) := by
  have saved := a.base.saved
  by_cases ok : x.regs[0] = 0
  · refine ⟨15,BitVec.ofNat 64 (72*j),memStore x.ram (ofilePointer n + 16) x.regs[12],
      ?_,?_,a.test.bind (k := 11) ?_⟩
    · intro eq
      have bad := congrArg BitVec.toNat eq
      rw [addr_nat (by omega)] at bad
      change 72*j = 0x4000000000000000 at bad
      omega
    · have pos := ofile16Nat valid
      have hi := valid.2
      refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
      intro p hp lo up
      unfold Window at hp
      omega
    intro y tested
    apply AvoidCert.bind (k := 8) (tested.update ok valid saved)
    rintro z ⟨pc,sp,r,ram⟩
    rw [← r,← ram]
    apply dentsPop pc sp
    · rw [ram,dentsOffsetPast valid _ _ (by decide) (by decide),saved.bx]
    · rw [ram,dentsOffsetPast valid _ _ (by decide) (by decide),saved.stride]
    · rw [ram,dentsOffsetPast valid _ _ (by decide) (by decide),saved.ret]
  refine ⟨12,0xfffffffffffffff2,x.ram,by decide,.refl _,a.test.bind (k := 8) ?_⟩
  intro y tested
  have pc := tested.pc
  rw [ite_eq_right ok] at pc
  rw [← tested.ram,← tested.fault]
  apply dentsPop pc tested.sp
  · rw [tested.ram,saved.bx]
  · rw [tested.ram,saved.stride]
  · rw [tested.ram,saved.ret]

theorem DentsCopied.endAtF (a0 : DentsCopied (view h).regs (view h).ram n j (view a))
    (handler : KernelHandler w e sig) (seg : SegEnd w e sig b l h k a)
    (bound : j ≤ 56) (valid : Fcntl.Valid n) :
    ∃ cost, Resume.PlanCost e sig (DentsLeaf w e sig) cost k a (DentsEndF w e sig b l h) := by
  obtain ⟨cost,r,data,nb,filter,cert⟩ := a0.finishF bound valid
  have path := Registry.PC.Avoid.followOther (i := k) (Widen.input fun _ hp => DentsProtected.input hp)
    handler seg.ready seg.kernel cert (.refl _)
  refine ⟨cost,path.history.weaken ?_⟩
  rintro u f ⟨span,_,rd,kc,kp,dk,mx,x,out,mt⟩
  obtain ⟨last,kept⟩ := dentsSegment (b := b) seg.ready rd kc kp dk mx span
  have all := seg.trans last
  have fr : Frame DentsProtected h.cpu.external f.cpu.external :=
    (a0.base.frame.mono fun _ hp => hp.before).trans kept
  have fields : Frame TableBytes h.cpu.external f.cpu.external := fr.mono fun _ hp => .inr hp
  have lastFrame : Frame Inputs data (view f).ram := out.ram ▸ mt.mem
  have total : Frame (Window 0x62a9c0 22) (view h).ram (view f).ram :=
    ((a0.base.frame.mono (Q := Window 0x62a9c0 22) fun _ hp => dentsFilterKeep hp).trans filter).trans
      (lastFrame.mono fun _ hp => (dentsFilterKeep hp).1)
  refine ⟨⟨all.body,all.ready,all.kernel,all.kept,all.data,all.backing,all.tables,all.memory,
    all.prior,all.mx,mt.pc.trans out.pc,by rw [mt.regs,out.sp],by rw [mt.regs,out.bx],
    by rw [mt.regs,out.stride],fr.mono fun _ hp => .inl (.inl hp),?_,TableBytes.channels fields⟩,?_,total⟩
  · intro rt
    exact rt.fields fields fun p _ _ hp => all.backing p hp
  · rw [mt.regs,out.value]
    exact nb

theorem dentsEarlyF {cost : Nat} {r : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e h) (kc : KernelState h)
    (nb : r ≠ KernelObjects.Dispatch.kBlock)
    (proof : Framed.Proof cost (view h) (Spilled (view h).regs (view h).ram r)) :
    Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost l h (DentsEndF w e sig b l h) := by
  refine (VisitChmod.followLeafV (k := l) b handler rd kc proof).weaken ?_
  rintro t c ⟨_,seg,z,out,mt⟩
  have back : StatReturn (view h).regs z.ram r z :=
    ⟨out.pc,out.sp,out.bx,out.stride,out.value,rfl⟩
  obtain ⟨last,value⟩ := back.endAt mt seg (out.frame.mono fun _ hp => hp.2) nb
  exact ⟨last,value,(out.frame.mono (Q := Window 0x62a9c0 22) fun _ hp => (dentsFilterKeep hp).2.1).trans
    (mt.mem.mono fun _ hp => (dentsFilterKeep hp).1)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
