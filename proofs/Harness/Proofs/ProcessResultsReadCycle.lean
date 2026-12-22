import Harness.Proofs.ProcessResultsReadResume
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness (literal)
open Harness.Proofs.ProcessResults (RegularRead)
open ToolsEffects (body1d87 body1e7f)
open Controller (word natWord)
open ResultIO (ReadLoop readLimit)

variable {r : KernelRun} {k n : Nat} {s t : CPU} {e : ResultIO.Event} {xs bs : Bytes}

structure ReadRequest (s : CPU) (xs : Bytes) : Prop where
  site : Binary.Site body1d87 s 0x1e07
  prior : PartialReply s xs
  limit : xs.length ≤ readLimit
  nr : gpr s 0 = 0
  fd : gpr s 7 = 2
  addr : gpr s 6 = inputArray
  len : gpr s 2 = 8192
  total : gpr s 8 = word xs.length
  source : gpr s 12 = inputArray
  saved : gpr s 14 = 2

inductive ReadEnd (s : CPU) : ResultIO.Observation → Prop
  | eof {data : Bytes} : Binary.Site body1e7f s 0x1ee8 → PartialReply s data →
      gpr s 8 = word data.length → ReadEnd s (.data data false)
  | marked {data : Bytes} : Binary.Site body1e7f s 0x1ee8 →
      PartialReply s (data ++ literal "\n[... truncated]") →
      gpr s 8 ≠ 0 → ReadEnd s (.data data true)
  | failed {v : Int} : Binary.Site body1d87 s 0x1dc8 → Descriptor s →
      (gpr s 13).toInt = v → ReadEnd s (.failed .read v)

inductive ReadNext (r : KernelRun) (k : Nat) (e : ResultIO.Event) (xs : Bytes) (t : CPU) : Prop
  | again {bs : Bytes} : ResultIO.FileCall r k e (.read 2 8192) →
      ResultIO.Chunk r k e bs → bs ≠ [] → ReadRequest t (xs ++ bs) → ReadNext r k e xs t
  | close {o : ResultIO.Observation} : ReadLoop r k xs [e] o →
      gpr t 0 = 5 → gpr t 7 = 2 → ReadEnd t o → ReadNext r k e xs t

theorem ReadResume.cycle (h : ReadResume r e s xs) (fd : gpr s 14 = 2)
    (space : StackRoom s) (call : ResultIO.FileCall r k e (.read 2 8192))
    (regular : 0 ≤ e.code r → RegularRead r k n e)
    (physical : ToolIO.PhysicalReads r k n) (origins : ToolIO.ReadOrigins r k n) :
    ∃ t, Route s t ∧ SavedSlots s t ∧ gpr t 5 = gpr s 5 ∧
      Changed s.external t.external (putFootprint s) ∧ ReadNext r k e xs t := by
  have code : (gpr s 0).toInt = e.code r := by rw [ResultIO.Event.code,h.here.regs]; rfl
  rcases Int.lt_trichotomy (e.code r) 0 with err | eof | ok
  · have sign : (gpr s 0).msb = true := by
      cases sign : (gpr s 0).msb with
      | true => rfl
      | false => rw [BitVec.toInt_eq_toNat_of_msb sign] at code; omega
    obtain ⟨t,path,sys,file,value,sp,bp⟩ := closeOnError h.site sign
    exact ⟨t,.ofLocal path.route,.same sp path.mem,bp,(by rw [path.mem]; exact .refl),.close (.error call err)
      sys (file.trans fd) (.failed path.toSite (h.prior.same path.mem).descriptor (by rw [value,code]))⟩
  · obtain ⟨bs,data⟩ := (regular (by omega)).chunk physical origins (by omega)
    have size := data.1
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by omega)
    have zero : gpr s 0 = 0 := by
      have count := (chunk_count data).1
      rw [h.here.regs] at count
      exact count
    obtain ⟨t,⟨_,l,q⟩,site,mem,sys,file,total,_,bp,sp⟩ := closeOnEof h.site h.prior.image zero
    exact ⟨t,(Route.ofLocal l).append q,.same sp mem,bp,(by rw [mem]; exact .refl),.close (.eof call data)
      sys (file.trans fd) (.eof site (h.prior.same mem) (total.trans h.total))⟩
  · obtain ⟨bs,u,data,input,stored⟩ := h.positive (regular (by omega)) physical origins ok
    by_cases fits : xs.length + bs.length ≤ 16320
    · obtain ⟨t,path,buf,sys,file,addr,len,total,source,saved,bp,sp⟩ := stored.again fits
      have delta : Changed s.external t.external (putFootprint s) := by
        rw [path.mem]; exact stored.frame
      have pos := input.positive
      exact ⟨t,stored.route.append path.route,.put space sp delta,bp,delta,
        .again call data (List.ne_nil_of_length_pos pos)
          ⟨path.toSite,buf,by rw [List.length_append]; exact fits,sys,file.trans fd,
            addr,len,total,source,saved.trans fd⟩⟩
    · have over := Nat.lt_of_not_ge fits
      obtain ⟨t,last⟩ := stored.mark input over
      exact ⟨t,stored.route.join last.route,.put space last.sp last.frame,last.bp,last.frame,
        .close (.truncated call data over) last.nr (last.fd.trans fd)
          (.marked last.site last.buf last.nonzero)⟩

end JobChannel.HTTPS.Agent.ProcessResults
