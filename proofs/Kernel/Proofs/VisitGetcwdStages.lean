import Kernel.Proofs.VisitGetcwdReplay
import Kernel.Proofs.FamilyFilesStatStages
import Kernel.Proofs.NicAdminGetcwdSub

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.SlotModel.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr entryAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe (Proof)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {x y z u : View}

def Result (r : Addr) : Prop := r = 0xfffffffffffffff3 ∨ GetcwdRax r

theorem Result.nonblocking {r : Addr} (h : Result r) : r ≠ KernelObjects.Dispatch.kBlock := by
  rcases h with rfl | permitted
  · decide
  exact permitted.notBlock

structure Back (x z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = x.regs[3]
  r15 : z.regs[15] = x.regs[15]
  keep : Frame KeepRec x.ram z.ram
  result : Result z.regs[0]

theorem Back.transfer (h : Back x z) (mt : Matches z u) : Back x u :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.bx],by rw [mt.regs,h.r15],
    h.keep.trans (mt.mem.mono fun _ hp => hp.inputs),by rw [mt.regs]; exact h.result⟩

theorem fromUnwind (h : GetcwdReturned x.regs y z) (fr : Frame KeepRec x.ram y.ram)
    (out : GetcwdRax y.regs[0]) : Back x z :=
  ⟨h.pc,h.sp,h.bx,h.r15,by rw [h.ram]; exact fr,.inr (by
    rw [h.keep 0 (by decide) (by decide)]; exact out)⟩

def Stage (i : Fin 16) (x z : View) : Prop :=
  Back x z ∨ (memLoad x.ram (fieldAddr i 708) 32 ≠ 0 ∧ Frame KeepRec x.ram z.ram ∧
    ∃ np, GetcwdCopyAt x.regs np z)

def Tail (i : Fin 16) (x y : View) : Prop :=
  ∃ m, Proof m y (fun z => ∀ v, Matches z v → Stage i x v)

theorem returned (h : Back x z) : Tail i x z :=
  ⟨0,.done fun _ mt => .inl (h.transfer mt)⟩

theorem pushKeep (m : Ram) :
    Frame KeepRec m (memStore m 0x123fea8 (0x204ff2 : Addr)) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro q hq lo hi
  have := KeepRec.bounds hq
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem loopTail (cap : memLoad x.ram (fieldAddr i 708) 32 ≠ 0)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (fin : LoopEndK (setupRam x.regs x.ram) x.regs[2] x.regs[7] x.regs[6] y) :
    Tail i x y := by
  have saves := setupSaves x.regs x.ram ret
  have fr := setupKeep x.regs x.ram
  rcases fin with ⟨np,npb,tail,frl⟩ | ⟨pc,sp,_,rax,frl⟩
  · have saved := RunGuardCold.Fresh.GetcwdSaves.loop saves frl
    have keep := fr.trans (frl.mono fun _ hp => KeepRec.loop hp)
    by_cases fits : (0x100 - np : Addr).toNat ≤ x.regs[2].toNat
    · refine ⟨9,(Framed.tailCall tail fits).weaken fun z h v mt =>
        .inr ⟨cap,?_,np,callCopyAt h saved npb mt⟩⟩
      refine keep.trans (Frame.trans ?_ (mt.mem.mono fun _ hp => hp.inputs))
      rw [h.mem]
      exact pushKeep _
    refine ⟨5+8,(Framed.tailEinval tail (by omega)).bind fun u hu => ?_⟩
    obtain ⟨upc,usp,_,ax,ram⟩ := hu
    have unwind : GetcwdUnwind x.regs u := ⟨upc,usp,by rw [ram]; exact saved⟩
    refine (Framed.getcwdUnwind unwind).weaken fun _ back v mt =>
      .inl (Back.transfer (fromUnwind (x := x) back ?_ (.inr (.inl ax))) mt)
    rw [ram]
    exact keep
  · have saved := RunGuardCold.Fresh.GetcwdSaves.loop saves frl
    have keep := fr.trans (frl.mono fun _ hp => KeepRec.loop hp)
    have out : GetcwdRax y.regs[0] := rax.elim (fun q => .inl q) (fun q => .inr (.inl q))
    exact ⟨8,(Framed.getcwdUnwind (rs := x.regs) ⟨pc,sp,saved⟩).weaken fun _ back _ mt =>
      .inl (Back.transfer (fromUnwind (x := x) back keep out) mt)⟩

theorem subdir (pc : x.pc = 0x204e80) (allowed : AllowedEntry i x)
    (parents : ∀ t, t < 256 → (KernelObjects.Ramfs.inoParent x.ram t).toNat < 256)
    (nz : memLoad x.ram (fieldAddr i 724) 32 ≠ 0)
    (live : memLoad x.ram (KernelObjects.Ramfs.inodeAddr
      (memLoad x.ram (fieldAddr i 724) 32).toNat + 28#64) 32 ≠ 0) :
    ∃ m, Proof m x (Tail i x) := by
  have bounds : ∀ c : BitVec 32, c.toNat < 256 →
      (parentOf (setupRam x.regs x.ram) c).toNat < 256 := by
    intro c hc
    rw [parentSetup _ _ c hc,parentIno _ c hc]
    exact parents _ hc
  obtain ⟨l1,l2,l3⟩ := setupLocals x.regs x.ram
  obtain ⟨n,loop⟩ := Framed.loopRunK (setupRam x.regs x.ram) x.regs[2] x.regs[7] x.regs[6]
    bounds l1 l2 l3 256 (by decide) (by decide) _ 0xff allowed.cwd (by decide)
  refine ⟨16+(12+n),AvoidCert.atPc pc ?_⟩
  refine (Framed.getcwdFrame (i := i) x.regs x.flags x.ram allowed.proc allowed.sp
    allowed.cap allowed.cwd live).bind fun y framed => ?_
  refine (Framed.subdirSetup x.regs x.ram framed nz).bind fun z start => ?_
  obtain ⟨head,mem,_⟩ := start
  exact (loop z head (by rw [mem]; exact Frame.refl _)).weaken fun _ h =>
    loopTail allowed.cap allowed.ret h

theorem root (pc : x.pc = 0x204e80) (allowed : AllowedEntry i x)
    (zero : memLoad x.ram (fieldAddr i 724) 32 = 0)
    (live : memLoad x.ram (KernelObjects.Ramfs.inodeAddr
      (memLoad x.ram (fieldAddr i 724) 32).toNat + 28#64) 32 ≠ 0) :
    ∃ m, Proof m x (Tail i x) := by
  have first := Framed.getcwdFrame (i := i) x.regs x.flags x.ram allowed.proc allowed.sp
    allowed.cap allowed.cwd live
  have init := AvoidCert.atPc pc first
  rw [zero] at init
  by_cases big : 2 ≤ x.regs[2].toNat
  · refine ⟨16+20,init.bind fun y h => (Framed.getcwdRootCall x.regs x.ram h big).weaken
      fun z hz => ⟨0,.done fun v mt => .inr ⟨allowed.cap,?_,0xfe,?_⟩⟩⟩
    · refine Frame.trans ?_ (mt.mem.mono fun _ hp => hp.inputs)
      rw [hz.mem]
      exact rootRamKeep _ _
    · have a := GetcwdRootCall.at hz allowed.ret mt
      exact ⟨a.pc,a.sp,a.len,a.src,a.count,a.user,a.proc,a.fetch,a.saves,by decide⟩
  · refine ⟨16+(16+8),init.bind fun y h =>
      (Framed.getcwdRootEinval x.regs x.ram h (by omega) allowed.ret).weaken ?_⟩
    rintro z ⟨u,bad,back⟩
    refine returned (fromUnwind (x := x) back ?_ (.inr (.inl bad.value)))
    rw [bad.mem]
    exact rootBadRamKeep _ _

theorem first (pc : x.pc = 0x204e80) (proc : x.regs[7] = entryAddr i)
    (sp : x.regs[4] = 0x123ff18) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (setup : memLoad x.ram (fieldAddr i 708) 32 ≠ 0 →
      AllowedEntry i x ∧ ∀ t, t < 256 → (KernelObjects.Ramfs.inoParent x.ram t).toNat < 256) :
    ∃ m, Proof m x (Tail i x) := by
  by_cases cap : memLoad x.ram (fieldAddr i 708) 32 = 0
  · refine ⟨4,AvoidCert.atPc pc ((Framed.getcwdDenied (i := i) x.regs x.flags x.ram
      proc sp ret cap).weaken fun z h => returned ⟨h.pc,h.sp,h.keep 3 (by decide) (by decide),
      h.keep 15 (by decide) (by decide),?_,.inl h.value⟩)⟩
    rw [h.memory]
    exact Frame.refl _
  obtain ⟨allowed,parents⟩ := setup cap
  by_cases dead : memLoad x.ram (KernelObjects.Ramfs.inodeAddr
      (memLoad x.ram (fieldAddr i 724) 32).toNat + 28#64) 32 = 0
  · refine ⟨8,AvoidCert.atPc pc ((Framed.getcwdNoEnt (i := i) x.regs x.flags x.ram
      proc sp ret cap allowed.cwd dead).weaken fun z h => returned ⟨h.pc,h.sp,
      h.keep 3 (by decide) (by decide),h.keep 15 (by decide) (by decide),?_,.inr (.inl h.value)⟩)⟩
    rw [h.memory]
    exact Frame.refl _
  by_cases zero : memLoad x.ram (fieldAddr i 724) 32 = 0
  · exact root pc allowed zero dead
  exact subdir pc allowed parents zero dead

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
