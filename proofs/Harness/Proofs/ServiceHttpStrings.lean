import Harness.Proofs.Service.ElfBytes
import Harness.Spec.Service.Http

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Http
open JobChannel.Harness (literal)

theorem ref277dd : RoSlice 0x277dd (bearer ++ [0]) := roBearer

theorem ref27212 : RoSlice 0x27212 (literal "\r\nContent-Length: " ++ [0]) := by decide +kernel

theorem ref2702b : RoSlice 0x2702b (literal "\r\n\r\n" ++ [0]) := by decide +kernel

theorem ref276d5 : RoSlice 0x276d5 (literal "HTTP/1.1 200 " ++ [0]) := by decide +kernel

theorem ref2742a : RoSlice 0x2742a (literal "application/json" ++ [0]) := by decide +kernel

theorem ref272f4 : RoSlice 0x272f4 (literal "application/json; charset=utf-8" ++ [0]) := by decide +kernel

theorem ref275ae : RoSlice 0x275ae (literal "!#$%&'*+-.^_`|~" ++ [0]) := by decide +kernel

theorem ref2776b : RoSlice 0x2776b (literal "content-type" ++ [0]) := by decide +kernel

theorem ref27483 : RoSlice 0x27483 (literal "content-length" ++ [0]) := by decide +kernel

theorem ref27552 : RoSlice 0x27552 (literal "transfer-encoding" ++ [0]) := by decide +kernel

theorem ref271f3 : RoSlice 0x271f3 (literal "content-encoding" ++ [0]) := by decide +kernel

theorem ref27204 : RoSlice 0x27204 (literal "trailer" ++ [0]) := by decide +kernel

theorem ref27710 : RoSlice 0x27710 (literal "upgrade" ++ [0]) := by decide +kernel

theorem ref27389 : RoSlice 0x27389 (literal "location" ++ [0]) := by decide +kernel

theorem ref2743b : RoSlice 0x2743b (literal "application/json;charset=utf-8" ++ [0]) := by decide +kernel

theorem ref27225 : RoSlice 0x27225 (literal "chunked" ++ [0]) := by decide +kernel

theorem ref27609 : RoSlice 0x27609 (literal "identity" ++ [0]) := by decide +kernel

end JobChannel.HTTPS.Agent.ServiceElf.Http
