import Kernel.Proofs.FamilyForkTameReplay
import Kernel.Proofs.SlotModelJournalFrame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c model : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {pc p : Addr} {op : Form}

theorem one_off (off : ¬ ServiceByte p) : ∀ i, i < 1 → ¬ ServiceByte (p + bump i) := by
  intro i hi
  have eq : i = 0 := by omega
  subst eq
  rw [show p + bump 0 = p from BitVec.add_zero p]
  exact off

theorem read8_slot (r : BitVec 3) (am : AddrMode) (x : View) (off : ¬ ServiceByte p) :
    SlotLocal (Kernel.Proofs.Direct.HighCert.Form.read8 p r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Read x.ram (x.ea am (3+am.tail.length)) p 1 at g
  have o1 := one_off off
  have rd : memLoad m p 8 = memLoad x.ram p 8 :=
    memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0) (fr _ (o1 i hi))
  refine ⟨⟨g.mapping,fun i hi => (fr _ (o1 i hi)) ▸ g.present i hi⟩,fun _ => ?_⟩
  change Effect.mk _ (x.put (gprNumber 0 0 r) ((memLoad m p 8).setWidth 64)) x.flags .none = _
  rw [rd]
  rfl

theorem store8X_slot (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ¬ ServiceByte p) : SlotLocal (Form.store8X p rex r am) x := by
  intro m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 1 at g
  have o1 := one_off off
  exact ⟨⟨g.mapping,fun i hi => (fr _ (o1 i hi)) ▸ g.present i hi⟩,fun _ => rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem TrapWitness.protectedStep (h : TrapWitness D J w e sig k b c o x pc op)
    (site : Site D pc op) (loc : ∀ y, SlotLocal op y)
    (off : ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q)
    (hb : Booted pin w e model) (actual : traceWith e sig model k = b) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) b) := by
  obtain ⟨t,issued,svc⟩ := h.bus
  refine ⟨?_,?_,?_⟩
  · intro q v mem
    rw [issued.log] at mem
    exact off _ q v mem
  · intro y r edge
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans svc.exactStep)
    have fr := svc.frame
    rw [issued.ram,(raised_fields (sig k) b).2.2.2.2.1] at fr
    rw [(raised_fields (sig k) b).2.2.2.2.1]
    exact (SlotModel.SysTransition.journalFrame _ (off _)).trans
      (fr.mono fun _ hit nic => RunSecurity.nic_outside_slot hb.1
        (nicAsyncDmaMemory_subset_nicMemory hb.1.1.nicMmioBaseValid nic) 0 hit)
  · intro m _ same
    obtain ⟨t',u,step,alt,rel⟩ :=
      ForkTame.Replay.memory h.ready h.clear site h.ip h.same h.guard loc m same
    have local' : RunSecurity.LocalService w e (raiseSignal (sig k) b) t'.external.ram := by
      rw [← actual]
      exact DmaRun.locality_at hb sig k _
    obtain ⟨obs,agree⟩ := RunSecurity.complete_local (RunSecurity.replacement same) rel
      (fun _ hit nic => RunSecurity.nic_outside_slot hb.1 nic 0 hit) local'
    refine ⟨?_,_,_,step.ram,alt.ram,rel.ram⟩
    change StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains
      (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) b))
      (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam (raiseSignal (sig k) b) m))
    rw [step.retire,alt.retire]
    exact ⟨obs,agree⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
