import Kernel.Proofs.UserInstrStrong
import Kernel.Proofs.UserInstrDebug
import Kernel.Proofs.UserInstrCanonical
import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.PairBoot

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def ValidData (seg : Segment) : Prop :=
  seg.descriptor_valid.isSome ∧
  (seg.descriptor_valid = some true → ∃ d, seg.descriptor = Runtime.InitializedBits.ofValue d)

structure Role (seg : Segment) (is64 : Bool) : Prop where
  code : seg.is_code = some false
  stack : seg.is_stack = some false
  data : seg.is_64bit_mode_data_segment = some is64

structure Segments {σ : Type} (t : X86.State σ) : Prop where
  ds : ValidData t.DS
  es : ValidData t.ES
  fs : ValidData t.FS
  gs : ValidData t.GS
  fsBase : ∃ a, Get_Segment_Base t.FS = .ok a
  gsBase : ∃ a, Get_Segment_Base t.GS = .ok a
  dsRole : Role t.DS false
  esRole : Role t.ES false
  fsRole : Role t.FS true
  gsRole : Role t.GS true

structure UserFields (t : BusCpu) : Prop where
  ss : t.SS.selector = 0x23
  stack : t.SS.is_stack = some true
  descriptor : t.SS.descriptor_valid = some true
  high : t.SS.descriptor_high = Runtime.InitializedBits.ofValue 0
  iopl : t.RFLAGS.extractLsb' 12 2 = 0
  vm : t.RFLAGS.extractLsb' 17 1 = 0
  sti : t.Event_Blocked.STI_BLOCKING = false
  concurrent : t.Concurrent_Exception.valid = false

structure FullReady (s : BusCpu) : Prop where
  ready : Ready s
  fields : UserFields s
  segments : Segments s
  masked : s.RFLAGS.extractLsb' 9 1 = 0

inductive Entered (s t : BusCpu) : Prop
  | syscall (n : Nat) (ip : Addr)
      (cpu : t = SysTransition.enter (finishDecoded false (afterFetches s n)) ip)
      (high : s.SS.descriptor_high = Runtime.InitializedBits.ofValue 0)
      (stack : s.SS.is_stack = some true)
  | int1 (n : Nat) (ip : Addr)
      (cpu : t = UserFault.int1Exit {finishDecoded false (afterFetches s n) with Next_IP := ip} ip)

structure Continued (s t : BusCpu) : Prop where
  mxcsrMask : t.FXSAVE_MXCSR_Mask = s.FXSAVE_MXCSR_Mask
  active : t.Thread_Status = .THREAD_ACTIVE
  aet : t.AET_EVENT_CTRL.ENABLE = s.AET_EVENT_CTRL.ENABLE
  event : t.Current_Event = s.Current_Event
  segments : Segments t
  user : t.CPL = 3 → UserFields t
  kernel : t.CPL = 0 → Entered s t
  debug : RetainDebug s t

def FullExit (i : Fin 16) (s : BusCpu) (r : Result Unit) (t : BusCpu) : Prop :=
  StrongExit i s r t ∧ (Returns r → Continued s t) ∧
    (r = .ok () → t.CPL = 3 → ResumeOK s t)

def FullReplay [Bindings] (i : Fin 16) (s : BusCpu) : Prop :=
  ∃ r t, Fetch_And_Execute.run s = some (r,t) ∧ FullExit i s r t ∧
  ∀ st m es, AgreeOn (ReadSet i) m s.external.ram → StackSupport s.external.ram m →
    ∃ u, Fetch_And_Execute.run (perturb s st m es) = some (r,u) ∧
      ReplayWith es t u s.external.ram m ∧ FullExit i (perturb s st m es) r u

variable {i : Fin 16} {s z : BusCpu}

theorem Segments.boot [NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    (hb : Booted pin w e b) : Segments b.cpu := by
  obtain ⟨d,hd,_⟩ := (entry hb).memory
  rw [boot_entry_eq hb hd]
  have nul (is64 : Bool) : ValidData (mkNullSeg is64) :=
    ⟨rfl,fun bad => by cases bad⟩
  have base : Get_Segment_Base (mkNullSeg true) = .ok 0 :=
    nullDataSegment_base (mkNullSeg true)
  exact ⟨nul false,nul false,nul true,nul true,⟨0,base⟩,⟨0,base⟩,
    ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem Segments.dsCode {σ : Type} {t : X86.State σ} (h : Segments t) : t.DS.is_code.isSome := by
  rw [h.dsRole.code]
  rfl

theorem Segments.dsData {σ : Type} {t : X86.State σ} (h : Segments t) :
    t.DS.is_64bit_mode_data_segment.isSome := by
  rw [h.dsRole.data]
  rfl

theorem Segments.transfer {σ τ : Type} {s : X86.State σ} {t : X86.State τ}
    (seg : Segments s) (ds : t.DS = s.DS)
    (es : t.ES = s.ES) (fs : t.FS = s.FS) (gs : t.GS = s.GS) : Segments t := by
  constructor <;> simp only [ds,es,fs,gs]
  · exact seg.ds
  · exact seg.es
  · exact seg.fs
  · exact seg.gs
  · exact seg.fsBase
  · exact seg.gsBase
  · exact seg.dsRole
  · exact seg.esRole
  · exact seg.fsRole
  · exact seg.gsRole

theorem FullReady.variant (h : FullReady s) (v : Prefix.Variant i s z) : FullReady z := by
  have ready := h.ready.variant v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact ⟨ready,⟨h.fields.ss,h.fields.stack,h.fields.descriptor,h.fields.high,h.fields.iopl,
    h.fields.vm,h.fields.sti,h.fields.concurrent⟩,h.segments.transfer rfl rfl rfl rfl,h.masked⟩

theorem FullReady.after (h : FullReady s) (n : Nat) : Continued s (afterFetches s n) := by
  refine ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,fun _ =>
    ⟨h.fields.ss,h.fields.stack,h.fields.descriptor,h.fields.high,h.fields.iopl,
      h.fields.vm,h.fields.sti,h.fields.concurrent⟩,?_,.fixed rfl rfl⟩
  intro eq
  have bad : (3 : Int) = 0 := h.ready.user.symm.trans eq
  contradiction

variable [Bindings]

theorem FullReplay.fetches (r : Result Unit) (n : Nat)
    (run : ∀ z, Prefix.Variant i s z → Fetch_And_Execute.run z = some (r,afterFetches z n))
    (post : ∀ z, Prefix.Variant i s z → FullExit i z r (afterFetches z n)) :
    FullReplay i s := by
  refine ⟨r,_,run s (.self i s),post s (.self i s),?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,run _ v,⟨rfl,rfl,rfl,rfl,fun _ h => h⟩,post _ v⟩

theorem FullReplay.gap {msg : String} (tag : msg.startsWith "unimplemented feature: ")
    (n : Nat) (run : ∀ z, Prefix.Variant i s z →
      Fetch_And_Execute.run z = some (.error (.externalFailure msg),afterFetches z n)) :
    FullReplay i s :=
  .fetches _ n run fun _ _ => ⟨⟨.gap tag,fun bad => False.elim bad⟩,fun bad => False.elim bad,
      fun bad => by contradiction⟩

theorem FullReplay.fault (h : FullReady s) (n : Nat) (info : Exception_Info)
    (vector : info.vector = GP_Exception ∨ info.vector = PF_Exception ∨ info.vector = UD_Exception)
    (run : ∀ z, Prefix.Variant i s z → Fetch_And_Execute.run z =
      some (.error (.raised (.Exception_Info info)),afterFetches z n)) : FullReplay i s :=
  .fetches _ n run fun _ v =>
    ⟨(h.variant v).ready.fault n info vector,fun _ => (h.variant v).after n,fun bad => by contradiction⟩

end Kernel.Proofs.Direct.UserInstr
