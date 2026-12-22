import Kernel.Proofs.PrepMemorySaved
import Kernel.Proofs.PrepCopyCalls

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {l : Loader} {x : View} {e : PlatformEnv} {m : Ram}

theorem ip20ad12 : PrepCert.Site 0x20ad12 (Form.lea 0x48 6 (.base 5 (.d32 0xffffff08))) :=
  ⟨PrepCert.Form.lea_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad19 : PrepCert.Site 0x20ad19 (Form.imm32 0xbf 0x801000) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad1e : PrepCert.Site 0x20ad1e (Form.imm32 0xba 40) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

structure SeedReady (w : InitialWorld) (e : PlatformEnv) (m : Ram) (x : View) : Prop where
  call : PrepCopy.CallInput 0x20ad23 0x801000 0x801000 0x123fef8 40 x
  last : Ends w x
  saved : Saved w e m x.ram

def seedView (x : View) : View :=
  ⟨0x20ad23,Vector.set (Vector.set (Vector.set x.regs 6 0x123fef8) 7 0x801000) 2 40,x.flags,x.ram⟩

theorem seed_ready (last : Ends w x) (saved : Saved w e m x.ram) :
    SeedReady w e m (seedView x) := by
  have k : Ends w (seedView x) := by
    apply last.kept
    intro i hi keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp [seedView,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
      Ne.symm keep.2.2.2.2]
  refine ⟨⟨rfl,k.sp,?_,?_,?_,?_,?_,?_⟩,k,saved⟩
  · simp [seedView]
  · simp [seedView]
  · simp [seedView,bump]
  · exact PrepRam.low_backed saved.bank (by decide) (by decide)
  · exact PrepRam.low_backed saved.bank (by decide) (by decide)
  · exact PrepRam.low_backed saved.bank (by decide) (by decide)

theorem seed_args (ip : x.pc = 0x20ad12) (last : Ends w x) (saved : Saved w e m x.ram) :
    PrepCert.Cert w l 3 x (SeedReady w e m) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20ad12 rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20ad19
    unfold inText; decide
  change PrepCert.Cert w l 2
    ⟨0x20ad19,x.put 6 ((x.regs[5]+(0xffffff08#32).signExtend 64).setWidth 64),x.flags,x.ram⟩ _
  rw [last.bp]
  refine PrepCert.Cert.issue ip20ad19 rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20ad1e
    unfold inText; decide
  refine PrepCert.Cert.issue ip20ad1e rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20ad23
    unfold inText; decide
  exact .done (seed_ready last saved)

def finishCost : Nat := 3 + ((1 + PrepCopy.Bus.cost 40) + recordCost)

theorem finish (hw : valid w) (h : l.Valid w e m) (ip : x.pc = 0x20ad12)
    (last : Ends w x) (saved : Saved w e (relocateAll l w m) x.ram) :
    PrepCert.Cert w l finishCost x (Written w l e m) := by
  refine (seed_args ip last saved).bind (k := (1 + PrepCopy.Bus.cost 40) + recordCost)
    fun _ ready => ?_
  exact (PrepCopy.callSeed ready.call).bind fun _ post =>
    SeedPost.records post hw h ready.last ready.saved

end Kernel.Proofs.Direct.PrepMemory
