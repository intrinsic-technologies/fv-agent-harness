import Kernel.Proofs.ProcessFilesMkdirSetup
import Kernel.Proofs.ProcessFilesChmodSourceSpec
import Kernel.Proofs.ProcessFilesReadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths (pathScratch)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Path PathAt AtPath Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}
  {z : View} {m : Ram} {path : Path}

def MkdirLookup (x : PlatformState) (i : Fin 16) (_h z : View) : Prop :=
  z.regs[0] = 0 → ProcessPath.Links x.cpu.external →
    ∀ {path}, PathAt x i x.cpu.GPR[7].toNat path →
      ProcessPath.Lookup x.cpu.external path z 0x123fedc 0x123fee0 0x629400

theorem mkdirResolveWith (plan : ProcessPath.Plan) (source : ArrivedSource)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) :
    ResolveWith (MkdirLookup (traceWith e sig b j) i) w e sig b j i ip := by
  intro l h arrived k a x hc mt steps handler inputs ks hm
  have frame : Frame (fun p => Inputs p ∧ ¬ pathScratch p) h.cpu.external a.cpu.external := by
    refine (hc.frame.mono ?_).trans (mt.mem.mono fun _ hp => hp.1)
    intro p hp hit
    apply hp.2
    left
    unfold Window at hit ⊢
    omega
  have orig := source (va := (traceWith e sig b j).cpu.GPR[7].toNat) ent call arrived steps frame
  obtain ⟨cost,_,run⟩ := plan (s := 0x123fe00) (ret := 0x204628) (k := k) handler inputs ks hm
    (mt.pc.trans hc.pc) (by rw [mt.regs]; exact hc.sp) ⟨by decide,by decide⟩ (hc.fetch mt)
    (by rw [mt.regs]; exact hc.proc) (by rw [mt.regs,hc.path]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,hc.name]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,hc.name,hc.path]; decide) (hc.outputs mt) (by decide)
  refine ⟨cost,CopyGuard.Caller.PlanCost.weaken run ?_⟩
  rintro _ _ ⟨result,z,post,rel⟩
  refine ⟨result,z,post.signed,rel,?_⟩
  intro ok links p atPath
  have va : (view a).regs[6].toNat = (traceWith e sig b j).cpu.GPR[7].toNat := by
    rw [mt.regs,hc.user,arrived.scalar.fd]
  have lookup := post.lookup ok orig va links atPath
  rw [mt.regs,hc.dir,hc.ino,hc.name] at lookup
  exact lookup

omit [Kernel.Proofs.NetworkConfig] in
theorem presentAtMkdir (lookup : ProcessPath.Lookup m path z 0x123fedc 0x123fee0 0x629400)
    (bound : (memLoad z.ram 0x123fee0 32).toNat < 256 ∨ memLoad z.ram 0x123fee0 32 = 0xffffffff)
    (existsCode : memLoad z.ram 0x123fee0 32 ≠ 0xffffffff ∨ memLoad z.ram 0x629400 8 = 0) :
    ∃ u, AtPath m path u := by
  rcases bound with hi | absent
  · exact ⟨⟨_,hi⟩,lookup.present _ rfl⟩
  obtain ⟨_,name,_,_,_,_,_,named⟩ := lookup.missing absent
  have first := named.bytes 0 (List.length_pos_iff.mpr named.nonempty)
  rw [show (0x629400 : Addr) + BitVec.ofNat 64 0 = 0x629400 by decide,
    existsCode.resolve_left (not_not_intro absent)] at first
  have zero : name[0]'(List.length_pos_iff.mpr named.nonempty) = 0 :=
    UInt8.toBitVec_inj.mp first.symm
  exact (named.clean (zero ▸ List.getElem_mem (l := name) (List.length_pos_iff.mpr named.nonempty))).elim

end Kernel.Proofs.Direct.ProcessFiles
