import Kernel.Proofs.ScheduleRunIretLive
import Kernel.Proofs.UserRunMemory

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem copied (old saved : Addr) (lo n j : Nat) (hj : j < 64) :
    (Runtime.setSlice old lo n (saved.extractLsb' lo n)).getLsbD j =
      if lo ≤ j ∧ j < lo + n then saved.getLsbD j else old.getLsbD j := by
  rw [getLsbD_setSlice _ _ _ _ _ hj]
  split
  · rename_i h
    rw [BitVec.getLsbD_extractLsb',decide_eq_true (show j-lo < n by omega),Bool.true_and,
      Nat.add_sub_cancel' h.1]
  · rfl

private theorem user_bit (old saved : Addr) (j : Nat)
    (pos : j = 9 ∨ j = 12 ∨ j = 13 ∨ j = 17) :
    (RunNmi.iretFlags old saved).getLsbD j =
      if j = 17 then old.getLsbD j else saved.getLsbD j := by
  have hj : j < 64 := by omega
  simp only [RunNmi.iretFlags,
    RFLAGS_Type.setCF,RFLAGS_Type.CF,RFLAGS_Type.setPF,RFLAGS_Type.PF,
    RFLAGS_Type.setAF,RFLAGS_Type.AF,RFLAGS_Type.setZF,RFLAGS_Type.ZF,
    RFLAGS_Type.setSF,RFLAGS_Type.SF,RFLAGS_Type.setTF,RFLAGS_Type.TF,
    RFLAGS_Type.setDF,RFLAGS_Type.DF,RFLAGS_Type.setOF,RFLAGS_Type.OF,
    RFLAGS_Type.setNT,RFLAGS_Type.NT,RFLAGS_Type.setRF,RFLAGS_Type.RF,
    RFLAGS_Type.setAC,RFLAGS_Type.AC,RFLAGS_Type.setID,RFLAGS_Type.ID,
    RFLAGS_Type.setIF,RFLAGS_Type.IF,RFLAGS_Type.setIOPL,RFLAGS_Type.IOPL,
    RFLAGS_Type.setVIF,RFLAGS_Type.VIF,RFLAGS_Type.setVIP,RFLAGS_Type.VIP,
    copied _ _ _ _ j hj]
  rcases pos with rfl|rfl|rfl|rfl <;> rfl

private theorem masked_bit (f : Addr) (j : Nat) (pos : j = 9 ∨ j = 12 ∨ j = 13) :
    (SysTransition.sanitize f).getLsbD j = false := by
  rw [SysTransition.sanitize,BitVec.getLsbD_or,BitVec.getLsbD_and]
  cases bit : f.getLsbD j <;> rcases pos with rfl|rfl|rfl <;> rfl

theorem flags (old f : Addr) (vm : old.extractLsb' 17 1 = 0) :
    let r := RunNmi.iretFlags old (SysTransition.sanitize f)
    r.extractLsb' 12 2 = 0 ∧ r.extractLsb' 9 1 = 0 ∧ r.extractLsb' 17 1 = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have choice : j = 0 ∨ j = 1 := by omega
    rcases choice with rfl | rfl <;>
      rw [BitVec.getLsbD_extractLsb',user_bit _ _ _ (by decide),
        ite_eq_right (by decide),masked_bit _ _ (by decide)] <;> rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [BitVec.getLsbD_extractLsb',user_bit _ _ _ (by decide),
      ite_eq_right (by decide),masked_bit _ _ (by decide)]
    rfl
  · rw [← vm]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',user_bit _ _ _ (by decide)]
    rfl

private theorem filtered_role {seg : Segment} {bit : Bool}
    (d : RunNmi.ValidData seg) (r : UserInstr.Role seg bit) : UserInstr.Role (RunNmi.filtered seg) bit := by
  rcases d.result.2 with ⟨eq,_⟩|eq
  · rw [eq]; exact r
  · rw [eq]; exact ⟨r.code,r.stack,r.data⟩

private theorem based_role {seg : Segment} (d : RunNmi.ValidData seg) (r : UserInstr.Role seg true) :
    UserInstr.Role (RunNmi.based seg) true := by
  unfold RunNmi.based
  split
  · exact ⟨r.code,r.stack,r.data⟩
  · exact filtered_role d r

variable {w : InitialWorld} {e : PlatformEnv} {a : PlatformState}
  {i : Fin 16} {ip usp fl f : Addr}

theorem post_segments (d : UserInstr.Segments a.cpu) :
    UserInstr.Segments (resumed e a ip usp fl).cpu := by
  have ds : RunNmi.ValidData a.cpu.DS := d.ds
  have es : RunNmi.ValidData a.cpu.ES := d.es
  have fs : RunNmi.ValidData a.cpu.FS := d.fs
  have gs : RunNmi.ValidData a.cpu.GS := d.gs
  exact ⟨ds.filtered,es.filtered,fs.based,gs.based,
    ⟨_,(RunNmi.base_eq fs d.fsBase).trans (RunNmi.readBase d.fsBase)⟩,
    ⟨_,(RunNmi.base_eq gs d.gsBase).trans (RunNmi.readBase d.gsBase)⟩,
    filtered_role ds d.dsRole,filtered_role es d.esRole,
    based_role fs d.fsRole,based_role gs d.gsRole⟩

theorem post_roles (e : PlatformEnv) (a : PlatformState) (ip usp fl : Addr) :
    SysTransition.UserRoles (resumed e a ip usp fl).cpu :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,RunNmi.ucs_flat⟩

theorem preserved (e : PlatformEnv) (a : PlatformState) (ip usp fl : Addr) :
    UserState.Preserves a.cpu (resumed e a ip usp fl).cpu :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem AtIret.memory (h : AtIret w e a ip usp fl) (m : UserRun.UserMemory a.cpu.external) :
    UserRun.UserMemory (resumed e a ip usp fl).cpu.external := by
  have r := h.ready
  have backing := UserRun.backing_after r.world h.bus r.dma r.bar m.trap m.slots (fun _ p => p)
  have region := h.serviced.region r.world
  refine ⟨m.holes.keep (region.mono fun _ hp => .inl (.inr (.inl hp))),
    m.installed.frame ?_,backing.1,h.serviced.backed r.world m.nmi,backing.2⟩
  apply region.mono
  intro p hp
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
  exact .inr (.inl ⟨hp.1,Nat.lt_trans hp.2 (by decide)⟩)

theorem AtIret.slot (h : AtIret w e a ip usp (SysTransition.sanitize f))
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (sys : UserState.System a.cpu) (image : UserState.Image a.cpu.external) :
    UserState.OnSlot i (resumed e a ip usp (SysTransition.sanitize f)) := by
  have r := h.ready
  exact ⟨root,image.frame (UserState.service_frame r.world h.bus.retire h.bus.ram r.dma r.bar),
    sys.transfer (preserved _ _ _ _ _),
    ⟨rfl,by rw [(post_roles e a ip usp (SysTransition.sanitize f)).cs]; decide,
      RunNmi.ucs_flat,(flags a.cpu.RFLAGS f r.vm).1,r.run.active,r.vmx⟩⟩

end Kernel.Proofs.Direct.Schedule.UserReturn
