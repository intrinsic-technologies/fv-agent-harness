import Kernel.Proofs.SysTransitionRaw
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessRun

variable {s : TraceStates} {j k nr : Nat} {i : Fin 16} {x : View} {ret : Addr}

def GuardBytes (p : Addr) : Prop := Window 0x20d1f0 4 p ∨ RoleBytes p

theorem GuardBytes.input {p : Addr} (hp : GuardBytes p) : Inputs p := by
  rcases hp with h|h
  · exact Workspace.input (.inl ⟨h.1,Nat.lt_trans h.2 (by decide)⟩)
  · exact .inl (role_workspace h)

theorem current_load (m : Ram) :
    memLoad m 0x20d1f0 32 = (ramReadU32 m lm.currentSlotAddr).toBitVec := by
  let bus : Uart.Bus := ⟨m,0,[],[]⟩
  exact (BusMemory.load_ram bus 0x20d1f0 32 (by decide)).symm.trans
    (BusMemory.load_dword bus 0x20d1f0 (by decide))

theorem same_current {m n : Ram} (fr : Frame GuardBytes m n) :
    ramReadU32 n lm.currentSlotAddr = ramReadU32 m lm.currentSlotAddr := by
  apply UInt32.toBitVec_inj.mp
  rw [← current_load,← current_load]
  exact fr.load ⟨by decide,by decide,fun _ a b => .inl ⟨a,b⟩⟩

theorem service_next (svc : Transport.service lm s k)
    (fr : Frame GuardBytes (s k).cpu.external (s (k+1)).cpu.external)
    (active : Transport.active (s (k+1)) 0) : Transport.service lm s (k+1) := by
  have eq := fr.mono (Q := RoleBytes) fun _ h => .inr h
  have state := role_eq eq 0 (off := lm.procStateOff) (by decide) (by decide)
  have live : Transport.live lm (s k) 0 := by
    obtain ⟨_,_,le,_,history⟩ := svc.1
    exact (history k le (Nat.le_refl k)).1
  have now : Transport.live lm (s (k+1)) 0 := by
    unfold FieldEq field at state
    unfold Transport.live
    rw [state]
    exact live
  exact ⟨extend_boot svc.1 now (same_fields (fun _ lo hi => role_eq eq 0 (by omega) hi)),
    active,(same_current fr).trans svc.2.2⟩

variable [Kernel.Proofs.NetworkConfig]

theorem request_next (req : Transport.request lm pin s j k nr)
    (fr : Frame GuardBytes (s k).cpu.external (s (k+1)).cpu.external)
    (root : (s (k+1)).cpu.CR3 = (s k).cpu.CR3)
    (kernel : (s (k+1)).cpu.CPL = 0) :
    Transport.request lm pin s j (k+1) nr := by
  obtain ⟨lt,entered,svc,number,prior⟩ := req
  refine ⟨by omega,entered,svc,number,?_⟩
  intro t lo hi
  by_cases old : t ≤ k
  · exact prior t lo old
  have eq : t = k+1 := by omega
  subst t
  have before := (prior k lt (Nat.le_refl _)).2
  refine ⟨kernel,service_next before fr ?_⟩
  unfold Transport.active
  rw [root]
  exact before.2.1

theorem permitted_iff (roles : Roles s j) (entered : Transport.entered pin s j i)
    (ready : field (s j) i lm.procStateOff = 1)
    (current : ramReadU32 (s j).cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (fr : Frame GuardBytes (s j).cpu.external x.ram) :
    Permitted i x ↔ Transport.service lm s j := by
  constructor
  · rintro ⟨rfl,_⟩
    exact (roles.active_service entered.2.1 ready current).1
  intro svc
  have eq : i = 0 := Option.some.inj (entered.2.1.symm.trans svc.2.1)
  subst i
  have fields := fr.mono (Q := RoleBytes) fun _ hp => .inr hp
  have cap : field (s j) 0 lm.procNetCapOff = 1 := (boot_now svc.1).net
  refine ⟨rfl,?_,?_,?_⟩
  · rw [current_load,same_current fr,svc.2.2]
    rfl
  · exact (fields.load (n := 32) (role_inside 0 (off := 688) (by decide) (by decide))).trans
      ((field_load (s j) 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec ready))
  · have value : memLoad x.ram 0x20d4d0 32 = 1 :=
      (fields.load (n := 32) (role_inside 0 (off := 704) (by decide) (by decide))).trans
        ((field_load (s j) 0 (off := 704) (by decide)).trans (congrArg UInt32.toBitVec cap))
    rw [value]
    decide

theorem raw_service (call : Caller i ret x) (roles : Roles s j)
    (entered : Transport.entered pin s j i) (svc : Transport.service lm s j)
    (ready : field (s j) i lm.procStateOff = 1)
    (current : ramReadU32 (s j).cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (fr : Frame GuardBytes (s j).cpu.external x.ram)
    (raw : regRax (s j).cpu = 34 ∨ regRax (s j).cpu = 35)
    (savedNr : number x = regRax (s j).cpu)
    (first : saved x 0x248 = regRdi (s j).cpu) (second : saved x 0x250 = regRsi (s j).cpu) :
    Cert 33 x (fun y => Handler x (regRax (s j).cpu).toNat ret y ∧
      y.regs[7] = 0x20d210 ∧ y.regs[6] = regRdi (s j).cpu ∧ y.regs[2] = regRsi (s j).cpu) := by
  have ok := (permitted_iff roles entered ready current fr).mpr svc
  refine (raw_allowed call (savedNr.symm ▸ raw) ok).weaken ?_
  intro y out
  have args := out.args 0
  rw [savedNr] at out
  exact ⟨out,(out.keep 7 (by decide) (by decide)).trans
    (call.proc.trans ((proc_zero i).mpr ok.1)),args.2.1.trans first,args.2.2.1.trans second⟩

end SlotModel.SysTransition
end Kernel.Proofs.Direct
