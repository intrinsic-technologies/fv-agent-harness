import Kernel.Proofs.PrepJoinData
import Kernel.Proofs.PrepJoinFills
import Kernel.Proofs.PrepTablesPair
import Kernel.Proofs.PrepNmiTss
import Kernel.Proofs.PrepNmiIdtRsp
import Kernel.Proofs.PrepRamAgreement
import Kernel.Proofs.PrepMsr

namespace Kernel.Proofs.Direct.PrepJoin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure TableImage (m r : Ram) : Prop where
  gdt : Frame (Window 0x1200000 4096) (PrepTables.markBusy m) r
  idt : ∀ n, Frame (Window 0x1201000 4096) (Descriptors.tables n) r
  tss : ∀ n, Frame (Window 0x1202000 0x2069) (Descriptors.tables n) r
  retained : Frame PrepRam.FinalKeep m r

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {hw : Hardware}
variable {cpu : X86.State Ram} {m r t : Ram}

theorem TableImage.transfer (h : TableImage m r)
    (f : Frame (fun p => PrepRam.Keep p ∧ Outside 0x20d20c 0x20d210 p) r t) :
    TableImage m t := by
  have keep (p : Addr) (lo : 0x1200000 ≤ p.toNat) (hi : p.toNat < 0x1204069) :
      PrepRam.Keep p ∧ Outside 0x20d20c 0x20d210 p := by
    refine ⟨⟨fun bad => ?_,.inr (.inl ⟨lo,by omega⟩)⟩,.inr (by omega)⟩
    have := bad.range
    omega
  refine ⟨h.gdt.trans (f.mono ?_),fun n => (h.idt n).trans (f.mono ?_),
    fun n => (h.tss n).trans (f.mono ?_),h.retained.trans (f.mono fun _ hp => ⟨hp.1,hp.2.1⟩)⟩
  all_goals
    intro p hp
    unfold Window at hp
    exact keep p (by omega) (by omega)

theorem TableImage.frame (h : TableImage m r) (f : Frame PrepRam.Keep r t) :
    TableImage m t := h.transfer (f.mono fun _ hp => hp.1)

namespace Early

def OffIdt (p : Addr) := ¬ Window 0x1201000 4096 p ∧ ¬ PrepNmi.Scratch true p

theorem offEarly (p : Addr) (hi : p.toNat < 0x1204069) : ¬ PrepNmi.Scratch true p := by
  intro h
  have := h.range
  omega

theorem beforeBusy {a : Ram} (seg : Frame (fun p => ¬ PrepNmi.Scratch true p) m a)
    (task : TaskImage a r) : Frame OffTask m r :=
  (seg.mono fun _ hp => hp.2).trans task.frame

theorem available (h : Frame OffTask m r) (a : PrepTables.Available m) :
    PrepTables.Available r := by
  apply a.frame (h.mono ?_)
  intro p hp
  unfold PrepTables.TaskArea at hp
  exact ⟨by unfold Window; omega,offEarly p (by omega)⟩

theorem taskKept {u : Ram}
    (busy : Frame (fun p => ¬ PrepNmi.Scratch true p) (PrepTables.markBusy r) u)
    (idt : Frame OffIdt u t) :
    Frame (Window 0x1202000 0x2069) r t := by
  intro p hp
  unfold Window at hp
  have clear := offEarly p (by omega)
  exact (idt p ⟨by unfold Window; omega,clear⟩).trans ((busy p clear).trans
    (PrepTables.busy_frame r p (by unfold Outside; omega)))

theorem firstTables {u : Ram} (before : Frame OffTask m r)
    (busy : Frame (fun p => ¬ PrepNmi.Scratch true p) (PrepTables.markBusy r) u)
    (idt : Frame OffIdt u t) :
    Frame (Window 0x1200000 4096) (PrepTables.markBusy m) t := by
  have f : Frame (Window 0x1200000 4096) m r := by
    apply before.mono
    intro p hp
    unfold Window at hp
    exact ⟨by unfold Window; omega,offEarly p (by omega)⟩
  refine (f.storeBoth _ _).trans (Frame.trans (busy.mono ?_) (idt.mono ?_))
  · intro p hp
    unfold Window at hp
    exact offEarly p (by omega)
  · intro p hp
    unfold Window at hp
    exact ⟨by unfold Window; omega,offEarly p (by omega)⟩

theorem otherBytes {u : Ram} (before : Frame OffTask m r)
    (busy : Frame (fun p => ¬ PrepNmi.Scratch true p) (PrepTables.markBusy r) u)
    (idt : Frame OffIdt u t) :
    Frame (fun p => Outside 0x1200000 0x1204069 p ∧ ¬ PrepNmi.Scratch true p) m t := by
  intro p hp
  obtain ⟨out,away⟩ := hp
  unfold Outside at out
  exact (idt p ⟨by unfold Window; omega,away⟩).trans ((busy p away).trans
    ((PrepTables.busy_frame r p (by unfold Outside; omega)).trans
      (before p ⟨by unfold Window; omega,away⟩)))

theorem taskPointer (ist : WordAt m 0x120202c 0x1209000)
    (f : Frame (Window 0x1202000 0x2069) m r) : WordAt r 0x120202c 0x1209000 := by
  have hit : ∀ j : Fin 8, Window 0x1202000 0x2069 ((0x120202c : Addr) + BitVec.ofNat 64 j.val) := by
    unfold Window
    decide
  exact ist.frame f fun j hj => hit ⟨j,hj⟩

variable [Kernel.Proofs.NetworkConfig]

theorem install (i : PrepPlan.Inputs w e l hw cpu) :
    Stage e hw (PrepPlan.Safe w l cpu.external) (PrepPlan.initial cpu) (fun s =>
      PrepTables.Permanent w l cpu.external e hw (PrepMsr.beforeMsr cpu) s ∧
      s.cpu.RIP = 0x2002e6 ∧ s.cpu.GPR[4] = 0x1240000 ∧
      TableImage cpu.external s.cpu.external ∧
      Frame (Outside 0x1200000 0x1600000) cpu.external s.cpu.external) := by
  have he : EnvValid c6iMetalLayout e := i.env
  apply (segments i).bind
  rintro a ⟨ha,pa,fa⟩
  apply (prepareTask he ha pa rfl).bind
  rintro b ⟨hb,pb,fb⟩
  have before := beforeBusy fa fb
  obtain ⟨_,zero,fields⟩ := fb.fields
  obtain ⟨task,ist⟩ := PrepNmiTss.compare zero fields fb.bitmap
  have tr : PrepTables.SystemTags b.cpu.TR := by
    rw [show b.cpu.TR = (selected e cpu).TR from congrArg (·.TR) hb.stable]
    exact ⟨rfl,rfl,rfl⟩
  have ld : PrepTables.SystemTags b.cpu.LDTR := by
    rw [show b.cpu.LDTR = (selected e cpu).LDTR from congrArg (·.LDTR) hb.stable]
    exact ⟨rfl,rfl,rfl⟩
  have free := available before (PrepTables.Available.longEntry i.long)
  apply (PrepTables.task_stage he hb pb tr ld free).bind
  rintro c ⟨hc,pc,fc⟩
  apply (zeroIdt he hc pc rfl).bind
  rintro d ⟨hd,pd,zeros,fd⟩
  have ktr : d.cpu.TR = DescriptorRead.ktr := congrArg (·.TR) hd.stable
  have ptr := taskPointer ist (taskKept fc fd)
  apply (PrepNmiIdt.activateRsp he hd pd zeros ktr ptr).weaken
  rintro s ⟨perm,ps,sp,idt,fs⟩
  have tail : Frame OffIdt c.cpu.external s.cpu.external := fd.trans fs
  have off := otherBytes before fc tail
  refine ⟨perm,ps,sp,⟨firstTables before fc tail,idt,
    fun n => (task n).trans (taskKept fc tail),off.mono ?_⟩,off.mono ?_⟩
  · intro p hp
    refine ⟨hp.2.2,?_⟩
    have range := hp.1.stack
    change ¬ (0x123ffd8 ≤ p.toNat ∧ p.toNat < 0x1240000)
    unfold Outside at range
    omega
  · intro p hp
    unfold Outside at hp
    refine ⟨by unfold Outside; omega,fun bad => ?_⟩
    have := bad.range
    omega

theorem program (i : PrepPlan.Inputs w e l hw cpu) :
    Stage e hw (PrepPlan.Safe w l cpu.external) (PrepPlan.initial cpu) (fun t =>
      (∃ s, PrepMsr.CallReady e hw w l cpu.external s t) ∧ t.pci = {} ∧
      Backed t.cpu.external ⟨0x100000,0x3ff00000⟩ ∧ TableImage cpu.external t.cpu.external ∧
      Frame (Outside 0x1200000 0x1600000) cpu.external t.cpu.external) := by
  apply (install i).bind
  rintro s ⟨h,pc,sp,tables,off⟩
  apply (PrepMsr.program i.env h.boundary h.safe h.ctx pc h.stable h.vector sp
    h.upper h.df h.flags).weaken
  intro t ht
  refine ⟨⟨s,ht⟩,ht.pci.trans h.pci,ht.toExit.backed h.bank,
    tables.frame (ht.frame.mono fun _ hp => hp.1),off.trans (ht.frame.mono ?_)⟩
  intro p hp
  unfold Outside at hp
  unfold PrepCert.Scratch
  omega

end Early
end Kernel.Proofs.Direct.PrepJoin
