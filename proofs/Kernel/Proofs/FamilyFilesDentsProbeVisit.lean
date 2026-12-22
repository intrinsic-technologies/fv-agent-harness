import Kernel.Proofs.FamilyFilesDentsRound
import Kernel.Proofs.VisitChmodBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {j i k : Nat} {p q r : Addr}

def DentsFromV (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j i : Nat) (p : Addr) : Prop :=
  ∀ {k a}, SlotModel.Ready w e a → KernelState a → DentsCursor j i (view a) →
    (view a).pc = p → ∃ cost, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig)
      cost k a (DentsPass w e sig b j i k a)

theorem dentsEndProbeV (handler : KernelHandler w e sig) (hi : i < 256)
    (leg : ∀ {x}, DentsCursor j i x → x.pc = p →
      ∃ n, Framed.Proof n x (fun y => DentsCursor j i y ∧ y.ram = x.ram ∧ y.pc = 0x204490)) :
    DentsFromV w e sig b j i p := by
  intro k a rd kc cur pc
  obtain ⟨n,move⟩ := leg cur pc
  have proof : Framed.Proof (n+3) (view a) (DentsNext j i (view a).ram) := by
    apply AvoidCert.bind (k := 3) move
    rintro y ⟨cursor,mem,next⟩
    rw [← mem]
    exact cursor.advance next hi
  refine ⟨n+3,(VisitChmod.followLeafV (k := k) b handler rd kc proof).weaken ?_⟩
  rintro t c ⟨_,seg,y,⟨cursor,mem,next⟩,mt⟩
  exact ⟨seg,mem ▸ mt.mem,cursor.transfer mt,mt.pc.trans next⟩

theorem dentsProbeStepV (handler : KernelHandler w e sig)
    (leg : ∀ {x}, DentsCursor j i x → x.pc = p → ∃ n, Framed.Proof n x (DentsProbe j i x.ram q r))
    (left : DentsFromV w e sig b j i q) (right : DentsFromV w e sig b j i r) :
    DentsFromV w e sig b j i p := by
  intro k a rd kc cur pc
  obtain ⟨n,probe⟩ := leg cur pc
  have first := VisitChmod.followLeafV (k := k) b handler rd kc probe
  suffices ∃ m, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (n+m) k a
      (DentsPass w e sig b j i k a) by
    obtain ⟨m,path⟩ := this
    exact ⟨n+m,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨_,seg,y,⟨cursor,mem,next⟩,mt⟩
  have fr : Frame Inputs (view a).ram (view c).ram := mem ▸ mt.mem
  have go : ∃ m, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) m t c
      (DentsPass w e sig b j i t c) := by
    rcases next with hit | hit
    · exact left seg.ready seg.kernel (cursor.transfer mt) (mt.pc.trans hit)
    · exact right seg.ready seg.kernel (cursor.transfer mt) (mt.pc.trans hit)
  obtain ⟨m,path⟩ := go
  refine ⟨m,path.weaken ?_⟩
  rintro u d ⟨tail,keep,last⟩
  exact ⟨seg.trans tail,fr.trans keep,last⟩

theorem dentsRoundV (handler : KernelHandler w e sig) (hi : i < 256) :
    DentsFromV w e sig b j i 0x20449a := by
  have advance : DentsFromV w e sig b j i 0x204490 :=
    dentsEndProbeV handler hi fun h pc => ⟨0,.done ⟨h,rfl,pc⟩⟩
  have take : DentsFromV w e sig b j i 0x20447f :=
    dentsEndProbeV handler hi fun h pc => ⟨2,h.take pc hi⟩
  have skip : DentsFromV w e sig b j i 0x2044d6 :=
    dentsEndProbeV handler hi fun h pc => ⟨1,h.skip pc⟩
  have choose : DentsFromV w e sig b j i 0x2044bd :=
    dentsProbeStepV handler (fun h pc => h.choose pc) take skip
  have offset : DentsFromV w e sig b j i 0x2044b8 :=
    dentsProbeStepV handler (fun h pc => ⟨2,h.offset pc⟩) advance choose
  have parent : DentsFromV w e sig b j i 0x2044af :=
    dentsProbeStepV handler (fun h pc => ⟨2,h.parent pc hi⟩) advance offset
  have links : DentsFromV w e sig b j i 0x2044a6 :=
    dentsProbeStepV handler (fun h pc => ⟨2,h.links pc hi⟩) advance parent
  intro k a rd kc cur pc
  exact dentsProbeStepV handler (fun h eq => ⟨3,h.id eq hi⟩) advance links rd kc cur pc

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
